import Base
import ../Spec.bend as S

# The checker's evaluator: terms to values and back.
#
# A value is a term computed as far as it goes, with closures for what is
# under a binder and levels for variables. A call of a def whose case
# tree cannot go on (an argument it matches is not known, or is missing)
# stays folded, as VRef; so does a call of a def whose body is a type
# (a datatype), until it is forced. Calls run by value: their arguments
# are computed once.
#
# Every recursion counts down a fuel, a depth: a value that runs out of
# it is VErr, which is equal to nothing.

type V is Data:
  VVar{+l: Nat, +sp: List<&2, VArg>}
  VRef{+k: Nat, +sp: List<&2, VArg>}
  VStk{+f: V, +q: S.Q, +x: V, +sp: List<&2, VArg>}
  VFun{+env: List<&2, V>, +t: S.Tm}
  VAll{+q: S.Q, +a: V, +b: Clo}
  VSig{+q: S.Q, +a: V, +b: Clo}
  VTup{+q: S.Q, +a: V, +b: V}
  VLab{+k: Nat}
  VEnu{+ks: List<&2, Nat>}
  VTyp{+q: V}
  VMin{+a: V, +b: V}
  VEql{+a: V, +b: V, +t: V}
  VRfl{}
  VRwt{+e: V, +env: List<&2, V>, +p: S.Tm, +f: V, +sp: List<&2, VArg>}
  VLazy{+env: List<&2, V>, +t: S.Tm}
  VErr{}

# an argument; a spine holds its arguments the last first
type VArg is Data:
  VArg{+q: S.Q, +v: V}

# What is under a binder: a term in its scope; a constant; the two
# closures of a pair match's type; or a motive, the scope with the
# variable at place i replaced.
type Clo is Data:
  CTm{+env: List<&2, V>, +t: S.Tm}
  CConst{+v: V}
  CPrjA{+q: S.Q, +r: S.Q, +b: Clo, +p: Clo}
  CPrjB{+r: S.Q, +a: V, +p: Clo}
  CMot{+env: List<&2, V>, +i: Nat, +rest: List<&2, MV>, +g: S.Tm}

# an argument of a match: the variable at place i (its type a term over
# the scope), or a value of type a
type MV is Data:
  MDep{+i: Nat, +q: S.Q, +t: S.Tm}
  MNon{+q: S.Q, +a: V}

# The book, by place
# ------------------

type BT is Data:
  BE{}
  BN{+d: Maybe<&2, S.Def>, +l: BT, +r: BT}

def even(n: Nat) -> Bool:
  Nat.is_eq(Nat.mod(n, 2n), 0n)

def bt.get(n: Nat, t: BT, +k: Nat) -> Maybe<&2, S.Def>:
  match n t k:
    case 0n u j:
      None{}
    case 1n+m BE{} j:
      None{}
    case 1n+m BN{d, l, r} 0n:
      d
    case 1n+m BN{d, l, r} 1n+p:
      bt.get(m, Bool.pick(BT, even(p), l, r), Nat.div(p, 2n))

def bt.l(t: BT) -> BT:
  match t:
    case BE{}:
      BE{}
    case BN{d, l, r}:
      l

def bt.r(t: BT) -> BT:
  match t:
    case BE{}:
      BE{}
    case BN{d, l, r}:
      r

def bt.d(t: BT) -> Maybe<&2, S.Def>:
  match t:
    case BE{}:
      None{}
    case BN{d, l, r}:
      d

def bt.put(left: Bool, +t: BT, n: BT) -> BT:
  match left:
    case True{}:
      BN{bt.d(t), n, bt.r(t)}
    case False{}:
      BN{bt.d(t), bt.l(t), n}

def bt.set(n: Nat, +t: BT, +k: Nat, d: S.Def) -> BT:
  match n k:
    case 0n j:
      t
    case 1n+m 0n:
      BN{Some{d}, bt.l(t), bt.r(t)}
    case 1n+m 1n+p:
      bt.put(even(p), t, bt.set(m, Bool.pick(BT, even(p), bt.l(t), bt.r(t)), Nat.div(p, 2n), d))

def bt.go(ds: List<&2, S.Def>, +k: Nat, t: BT) -> BT:
  match ds:
    case Nil{}:
      t
    case Con{d, r}:
      bt.go(r, 1n+k, bt.set(40n, t, k, d))

def bt.of(bk: S.Book) -> BT:
  bt.go(bk, 0n, BE{})

def df(bk: BT, k: Nat) -> Maybe<&2, S.Def>:
  bt.get(40n, bk, k)

# Small things
# ------------

def env.at(env: List<&2, V>, i: Nat) -> V:
  match env i:
    case Nil{} j:
      VErr{}
    case Con{h, t} 0n:
      h
    case Con{h, t} 1n+p:
      env.at(t, p)

def env.set(env: List<&2, V>, i: Nat, v: V) -> List<&2, V>:
  match env i:
    case Nil{} j:
      Nil{}
    case Con{h, t} 0n:
      Con{v, t}
    case Con{h, t} 1n+p:
      Con{h, env.set(t, p, v)}

def var(l: Nat) -> V:
  VVar{l, Nil{}}

# the meet of two quantities, as far as they are known
def vmin(a: V, b: V) -> V:
  match a b:
    case VLab{2n} y:
      y
    case x VLab{2n}:
      x
    case VLab{0n} y:
      VLab{0n}
    case x VLab{0n}:
      VLab{0n}
    case VLab{1n} VLab{1n}:
      VLab{1n}
    case x y:
      VMin{x, y}

# a def whose body, under its lambdas, is a type: it is unfolded only
# where its shape is asked for
def lazy(v: S.Tm) -> Bool:
  match v:
    case S.Lam{q, f}:
      lazy(f)
    case S.Sig{q, a, b}:
      True{}
    case S.All{q, a, b}:
      True{}
    case S.Enu{ks}:
      True{}
    case S.Typ{q}:
      True{}
    case S.Eql{a, b, t}:
      True{}
    case o:
      False{}

def fuel() -> Nat:
  10000000n

# The machine
# -----------

type EO is Data:
  EEv{+env: List<&2, V>, +t: S.Tm}
  EAp{+f: V, +q: S.Q, +x: V}
  ESp{+f: V, +sp: List<&2, VArg>}
  ECl{+c: Clo, +v: V}
  EMo{+env: List<&2, V>, +rest: List<&2, MV>, +g: S.Tm}
  ECa{+k: Nat, +sp: List<&2, VArg>, +d: Maybe<&2, S.Def>}
  ECb{+c: Bool, +k: Nat, +sp: List<&2, VArg>, +v: S.Tm}
  EWk{+k: Nat, +sp: List<&2, VArg>, +env: List<&2, V>, +t: S.Tm, +as: List<&2, VArg>}
  EWa{+c: Bool, +k: Nat, +sp: List<&2, VArg>, +env: List<&2, V>, +q: S.Q, +f: S.Tm, +v: Nat, +as: List<&2, VArg>}
  EWm{+c: Bool, +k: Nat, +sp: List<&2, VArg>, +env: List<&2, V>, +h: S.Tm, +m: S.Tm, +q: S.Q, +i: Nat, +as: List<&2, VArg>}
  EMt{+c: Bool, +env: List<&2, V>, +h: S.Tm, +m: S.Tm, +q: S.Q, +j: Nat}
  EFo{+v: V}
  EFd{+d: Maybe<&2, S.Def>, +k: Nat, +sp: List<&2, VArg>}
  EFe{+c: Bool, +v: S.Tm, +k: Nat, +sp: List<&2, VArg>}
  ERw{+e: V, +env: List<&2, V>, +p: S.Tm, +f: V}
  ETy{+ty: V, +sp: List<&2, VArg>}
  ETz{+ty: V, +x: V, +sp: List<&2, VArg>}
  ELz{+v: V}

def ev(+f: Nat, +bk: BT, op: EO) -> V:
  match f op:
    case 0n o:
      VErr{}
    case 1n+g EEv{env, S.Var{i}}:
      env.at(env, i)
    case 1n+g EEv{env, S.Ref{k}}:
      ev(g, bk, ECa{k, Nil{}, df(bk, k)})
    case 1n+g EEv{env, S.Ann{x, t}}:
      ev(g, bk, EEv{env, x})
    case 1n+g EEv{env, S.Let{q, v, b}}:
      ev(g, bk, EEv{Con{ev(g, bk, EEv{env, v}), env}, b})
    case 1n+g EEv{env, S.Typ{q}}:
      VTyp{ev(g, bk, ELz{ev(g, bk, EEv{env, q})})}
    case 1n+g EEv{env, S.Min{a, b}}:
      vmin(ev(g, bk, ELz{ev(g, bk, EEv{env, a})}), ev(g, bk, ELz{ev(g, bk, EEv{env, b})}))
    case 1n+g EEv{env, S.All{q, a, b}}:
      VAll{q, ev(g, bk, EEv{env, a}), CTm{env, b}}
    case 1n+g EEv{env, S.Lam{q, b}}:
      VFun{env, S.Lam{q, b}}
    case 1n+g EEv{env, S.Ap{q, a, x}}:
      ev(g, bk, EAp{ev(g, bk, EEv{env, a}), q, ev(g, bk, EEv{env, x})})
    case 1n+g EEv{env, S.Sig{q, a, b}}:
      VSig{q, ev(g, bk, EEv{env, a}), CTm{env, b}}
    case 1n+g EEv{env, S.Tup{q, a, b}}:
      VTup{q, ev(g, bk, EEv{env, a}), ev(g, bk, EEv{env, b})}
    case 1n+g EEv{env, S.Prj{h}}:
      VFun{env, S.Prj{h}}
    case 1n+g EEv{env, S.Enu{ks}}:
      VEnu{ks}
    case 1n+g EEv{env, S.Lab{k}}:
      VLab{k}
    case 1n+g EEv{env, S.Mat{k, h, m}}:
      VFun{env, S.Mat{k, h, m}}
    case 1n+g EEv{env, S.Efq{}}:
      VFun{env, S.Efq{}}
    case 1n+g EEv{env, S.Eql{a, b, t}}:
      VEql{ev(g, bk, EEv{env, a}), ev(g, bk, EEv{env, b}), ev(g, bk, EEv{env, t})}
    case 1n+g EEv{env, S.Rfl{}}:
      VRfl{}
    case 1n+g EEv{env, S.Rwt{e, p, b}}:
      ev(g, bk, ERw{ev(g, bk, ELz{ev(g, bk, EEv{env, e})}), env, p, ev(g, bk, EEv{env, b})})
    case 1n+g EAp{VLazy{e, t}, q, x}:
      ev(g, bk, EAp{ev(g, bk, EEv{e, t}), q, x})
    case 1n+g EAp{VFun{env, S.Lam{p, b}}, q, x}:
      ev(g, bk, EEv{Con{x, env}, b})
    case 1n+g EAp{VFun{env, S.Prj{h}}, q, VLazy{e, t}}:
      ev(g, bk, EAp{VFun{env, S.Prj{h}}, q, ev(g, bk, EEv{e, t})})
    case 1n+g EAp{VFun{env, S.Mat{k, h, m}}, q, VLazy{e, t}}:
      ev(g, bk, EAp{VFun{env, S.Mat{k, h, m}}, q, ev(g, bk, EEv{e, t})})
    case 1n+g EAp{VFun{env, S.Prj{h}}, q, VTup{r, a, b}}:
      ev(g, bk, EAp{ev(g, bk, EAp{ev(g, bk, EEv{env, h}), S.q.fld(r, q), a}), q, b})
    case 1n+g EAp{VFun{env, S.Mat{k, h, m}}, q, VLab{j}}:
      ev(g, bk, EMt{Nat.is_eq(j, k), env, h, m, q, j})
    case 1n+g EAp{VFun{env, t}, q, x}:
      VStk{VFun{env, t}, q, x, Nil{}}
    case 1n+g EAp{VVar{l, sp}, q, x}:
      VVar{l, Con{VArg{q, x}, sp}}
    case 1n+g EAp{VRef{k, sp}, q, x}:
      ev(g, bk, ECa{k, Con{VArg{q, x}, sp}, df(bk, k)})
    case 1n+g EAp{VStk{a, p, y, sp}, q, x}:
      VStk{a, p, y, Con{VArg{q, x}, sp}}
    case 1n+g EAp{VRwt{e, env, p, b, sp}, q, x}:
      VRwt{e, env, p, b, Con{VArg{q, x}, sp}}
    case 1n+g EAp{a, q, x}:
      VErr{}
    case 1n+g EMt{True{}, env, h, m, q, j}:
      ev(g, bk, EEv{env, h})
    case 1n+g EMt{False{}, env, h, m, q, j}:
      ev(g, bk, EAp{ev(g, bk, EEv{env, m}), q, VLab{j}})
    case 1n+g ESp{a, Nil{}}:
      a
    case 1n+g ESp{a, Con{VArg{q, x}, r}}:
      ev(g, bk, ESp{ev(g, bk, EAp{a, q, x}), r})
    case 1n+g ECl{CTm{env, t}, v}:
      ev(g, bk, EEv{Con{v, env}, t})
    case 1n+g ECl{CConst{u}, v}:
      u
    case 1n+g ECl{CPrjA{q, r, b, p}, v}:
      VAll{q, ev(g, bk, ECl{b, v}), CPrjB{r, v, p}}
    case 1n+g ECl{CPrjB{r, a, p}, v}:
      ev(g, bk, ECl{p, VTup{r, a, v}})
    case 1n+g ECl{CMot{env, i, rest, t}, v}:
      ev(g, bk, EMo{env.set(env, i, v), rest, t})
    case 1n+g EMo{env, Nil{}, t}:
      ev(g, bk, EEv{env, t})
    case 1n+g EMo{env, Con{MDep{i, q, a}, r}, t}:
      VAll{q, ev(g, bk, EEv{env, a}), CMot{env, i, r, t}}
    case 1n+g EMo{env, Con{MNon{q, a}, r}, t}:
      VAll{q, a, CMot{env, 9999999n, r, t}}
    case 1n+g ECa{k, sp, Some{S.Def{t, v}}}:
      ev(g, bk, ECb{lazy(v), k, sp, v})
    case 1n+g ECa{k, sp, None{}}:
      VErr{}
    case 1n+g ECb{True{}, k, sp, v}:
      VRef{k, sp}
    case 1n+g ECb{False{}, k, sp, v}:
      ev(g, bk, EWk{k, sp, Nil{}, v, List.reverse(&2, VArg, sp)})
    case 1n+g EWk{k, sp, env, S.Lam{p, b}, Con{VArg{q, x}, r}}:
      ev(g, bk, EWk{k, sp, Con{x, env}, b, r})
    case 1n+g EWk{k, sp, env, S.Lam{p, b}, Nil{}}:
      VRef{k, sp}
    case 1n+g EWk{k, sp, env, S.Prj{h}, Con{VArg{q, VLazy{e, t}}, s}}:
      ev(g, bk, EWk{k, sp, env, S.Prj{h}, Con{VArg{q, ev(g, bk, EEv{e, t})}, s}})
    case 1n+g EWk{k, sp, env, S.Mat{j, h, m}, Con{VArg{q, VLazy{e, t}}, s}}:
      ev(g, bk, EWk{k, sp, env, S.Mat{j, h, m}, Con{VArg{q, ev(g, bk, EEv{e, t})}, s}})
    case 1n+g EWk{k, sp, env, S.Prj{h}, Con{VArg{q, VTup{r, a, b}}, s}}:
      ev(g, bk, EWk{k, sp, env, h, Con{VArg{S.q.fld(r, q), a}, Con{VArg{q, b}, s}}})
    case 1n+g EWk{k, sp, env, S.Prj{h}, as}:
      VRef{k, sp}
    case 1n+g EWk{k, sp, env, S.Mat{j, h, m}, Con{VArg{q, VLab{i}}, s}}:
      ev(g, bk, EWm{Nat.is_eq(i, j), k, sp, env, h, m, q, i, s})
    case 1n+g EWk{k, sp, env, S.Mat{j, h, m}, as}:
      VRef{k, sp}
    case 1n+g EWk{k, sp, env, S.Efq{}, as}:
      VRef{k, sp}
    case 1n+g EWk{k, sp, env, S.Ap{q, a, S.Var{v}}, as}:
      ev(g, bk, EWa{S.takes(S.head(a)), k, sp, env, q, a, v, as})
    case 1n+g EWk{k, sp, env, t, as}:
      ev(g, bk, ESp{ev(g, bk, EEv{env, t}), as})
    case 1n+g EWa{True{}, k, sp, env, q, a, v, as}:
      ev(g, bk, EWk{k, sp, env, a, Con{VArg{q, env.at(env, v)}, as}})
    case 1n+g EWa{False{}, k, sp, env, q, a, v, as}:
      ev(g, bk, ESp{ev(g, bk, EEv{env, S.Ap{q, a, S.Var{v}}}), as})
    case 1n+g EWm{True{}, k, sp, env, h, m, q, i, s}:
      ev(g, bk, EWk{k, sp, env, h, s})
    case 1n+g EWm{False{}, k, sp, env, h, m, q, i, s}:
      ev(g, bk, EWk{k, sp, env, m, Con{VArg{q, VLab{i}}, s}})
    case 1n+g ELz{VLazy{e, t}}:
      ev(g, bk, ELz{ev(g, bk, EEv{e, t})})
    case 1n+g ELz{v}:
      v
    case 1n+g EFo{VLazy{e, t}}:
      ev(g, bk, EFo{ev(g, bk, EEv{e, t})})
    case 1n+g EFo{VRef{k, sp}}:
      ev(g, bk, EFd{df(bk, k), k, sp})
    case 1n+g EFo{v}:
      v
    case 1n+g EFd{Some{S.Def{t, v}}, k, sp}:
      ev(g, bk, EFe{lazy(v), v, k, sp})
    case 1n+g EFd{None{}, k, sp}:
      VErr{}
    case 1n+g EFe{True{}, v, k, sp}:
      ev(g, bk, ESp{ev(g, bk, EEv{Nil{}, v}), List.reverse(&2, VArg, sp)})
    case 1n+g EFe{False{}, v, k, sp}:
      VRef{k, sp}
    case 1n+g ERw{VRfl{}, env, p, b}:
      b
    case 1n+g ERw{e, env, p, b}:
      VRwt{e, env, p, b, Nil{}}
    case 1n+g ETy{ty, Nil{}}:
      ty
    case 1n+g ETy{ty, Con{VArg{q, x}, r}}:
      ev(g, bk, ETz{ev(g, bk, EFo{ty}), x, r})
    case 1n+g ETz{VAll{p, a, c}, x, r}:
      ev(g, bk, ETy{ev(g, bk, ECl{c, x}), r})
    case 1n+g ETz{ty, x, r}:
      VErr{}

def eval(bk: BT, env: List<&2, V>, t: S.Tm) -> V:
  ev(fuel(), bk, EEv{env, t})

def clo(bk: BT, c: Clo, v: V) -> V:
  ev(fuel(), bk, ECl{c, v})

# v computed, if it was put off
def wake(bk: BT, v: V) -> V:
  ev(fuel(), bk, ELz{v})

def force(bk: BT, v: V) -> V:
  ev(fuel(), bk, EFo{v})

def mot(bk: BT, env: List<&2, V>, rest: List<&2, MV>, t: S.Tm) -> V:
  ev(fuel(), bk, EMo{env, rest, t})

# the type of f(sp), f of type ty; sp the first argument first
def ty.app(bk: BT, ty: V, sp: List<&2, VArg>) -> V:
  ev(fuel(), bk, ETy{ty, sp})

# Values as terms
# ---------------

type QO is Data:
  QV{+l: Nat, +v: V}
  QS{+l: Nat, +h: S.Tm, +sp: List<&2, VArg>}

def qt(+f: Nat, +bk: BT, op: QO) -> S.Tm:
  match f op:
    case 0n o:
      S.Ref{900009n}
    case 1n+g QV{l, VVar{k, sp}}:
      qt(g, bk, QS{l, S.Var{Nat.sub(Nat.sub(l, 1n), k)}, List.reverse(&2, VArg, sp)})
    case 1n+g QV{l, VRef{k, sp}}:
      qt(g, bk, QS{l, S.Ref{k}, List.reverse(&2, VArg, sp)})
    case 1n+g QV{l, VStk{a, q, x, sp}}:
      qt(g, bk, QS{l, S.Ap{q, qt(g, bk, QV{l, a}), qt(g, bk, QV{l, x})}, List.reverse(&2, VArg, sp)})
    case 1n+g QV{l, VFun{env, S.Lam{p, b}}}:
      S.Lam{p, qt(g, bk, QV{1n+l, eval(bk, Con{var(l), env}, b)})}
    case 1n+g QV{l, VFun{env, S.Prj{h}}}:
      S.Prj{qt(g, bk, QV{l, eval(bk, env, h)})}
    case 1n+g QV{l, VFun{env, S.Mat{k, h, m}}}:
      S.Mat{k, qt(g, bk, QV{l, eval(bk, env, h)}), qt(g, bk, QV{l, eval(bk, env, m)})}
    case 1n+g QV{l, VFun{env, t}}:
      S.Efq{}
    case 1n+g QV{l, VAll{q, a, c}}:
      S.All{q, qt(g, bk, QV{l, a}), qt(g, bk, QV{1n+l, clo(bk, c, var(l))})}
    case 1n+g QV{l, VSig{q, a, c}}:
      S.Sig{q, qt(g, bk, QV{l, a}), qt(g, bk, QV{1n+l, clo(bk, c, var(l))})}
    case 1n+g QV{l, VTup{q, a, b}}:
      S.Tup{q, qt(g, bk, QV{l, a}), qt(g, bk, QV{l, b})}
    case 1n+g QV{l, VLab{k}}:
      S.Lab{k}
    case 1n+g QV{l, VEnu{ks}}:
      S.Enu{ks}
    case 1n+g QV{l, VTyp{q}}:
      S.Typ{qt(g, bk, QV{l, q})}
    case 1n+g QV{l, VMin{a, b}}:
      S.Min{qt(g, bk, QV{l, a}), qt(g, bk, QV{l, b})}
    case 1n+g QV{l, VEql{a, b, t}}:
      S.Eql{qt(g, bk, QV{l, a}), qt(g, bk, QV{l, b}), qt(g, bk, QV{l, t})}
    case 1n+g QV{l, VRfl{}}:
      S.Rfl{}
    case 1n+g QV{l, VRwt{e, env, p, b, sp}}:
      qt(g, bk, QS{l, S.Rwt{qt(g, bk, QV{l, e}), qt(g, bk, QV{2n+l, eval(bk, Con{var(1n+l), Con{var(l), env}}, p)}), qt(g, bk, QV{l, b})}, List.reverse(&2, VArg, sp)})
    case 1n+g QV{l, VLazy{e, t}}:
      qt(g, bk, QV{l, eval(bk, e, t)})
    case 1n+g QV{l, VErr{}}:
      S.Ref{900009n}
    case 1n+g QS{l, h, Nil{}}:
      h
    case 1n+g QS{l, h, Con{VArg{q, x}, r}}:
      qt(g, bk, QS{l, S.Ap{q, h, qt(g, bk, QV{l, x})}, r})

# v as a term under l binders
def quote(bk: BT, l: Nat, v: V) -> S.Tm:
  qt(fuel(), bk, QV{l, v})

def nats.eq(a: List<&2, Nat>, b: List<&2, Nat>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, r} Con{y, s}:
      Bool.and(Nat.is_eq(x, y), nats.eq(r, s))
    case c d:
      False{}

# Terms that are one text
# -----------------------

def same.tm(a: S.Tm, b: S.Tm) -> Bool:
  match a b:
    case S.Var{i} S.Var{j}:
      Nat.is_eq(i, j)
    case S.Ref{i} S.Ref{j}:
      Nat.is_eq(i, j)
    case S.Ann{x, t} S.Ann{y, u}:
      Bool.and(same.tm(x, y), same.tm(t, u))
    case S.Let{q, v, f} S.Let{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(same.tm(v, w), same.tm(f, g)))
    case S.Typ{q} S.Typ{p}:
      same.tm(q, p)
    case S.Min{x, t} S.Min{y, u}:
      Bool.and(same.tm(x, y), same.tm(t, u))
    case S.All{q, v, f} S.All{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(same.tm(v, w), same.tm(f, g)))
    case S.Lam{q, f} S.Lam{p, g}:
      Bool.and(S.q.eq(q, p), same.tm(f, g))
    case S.Ap{q, v, f} S.Ap{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(same.tm(v, w), same.tm(f, g)))
    case S.Sig{q, v, f} S.Sig{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(same.tm(v, w), same.tm(f, g)))
    case S.Tup{q, v, f} S.Tup{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(same.tm(v, w), same.tm(f, g)))
    case S.Prj{f} S.Prj{g}:
      same.tm(f, g)
    case S.Enu{ks} S.Enu{js}:
      nats.eq(ks, js)
    case S.Lab{i} S.Lab{j}:
      Nat.is_eq(i, j)
    case S.Mat{i, v, f} S.Mat{j, w, g}:
      Bool.and(Nat.is_eq(i, j), Bool.and(same.tm(v, w), same.tm(f, g)))
    case S.Efq{} S.Efq{}:
      True{}
    case S.Eql{x, v, f} S.Eql{y, w, g}:
      Bool.and(same.tm(x, y), Bool.and(same.tm(v, w), same.tm(f, g)))
    case S.Rfl{} S.Rfl{}:
      True{}
    case S.Rwt{x, v, f} S.Rwt{y, w, g}:
      Bool.and(same.tm(x, y), Bool.and(same.tm(v, w), same.tm(f, g)))
    case x y:
      False{}

# Conversion
# ----------


type NP is Data:
  NP{+l: Nat, +a: V, +b: V}

type NO is Data:
  NV{+l: Nat, +a: V, +b: V}
  NQ{+c: Bool, +l: Nat, +a: V, +b: V}
  NF{+l: Nat, +a: V, +b: V}
  NS{+l: Nat, +a: List<&2, VArg>, +b: List<&2, VArg>}
  NA{+c: Bool, +n: NO}
  NL{+ps: List<&2, NP>}
  NE{+l: Nat, +a: List<&2, V>, +b: List<&2, V>}

# Whether two values are one: the same folded call on equal arguments,
# or, once forced, the same shape on equal parts. Quantities on
# arguments, pairs and lambdas are not compared: the types settle them.
def cv(+f: Nat, +bk: BT, op: NO) -> Bool:
  match f op:
    case 0n o:
      False{}
    case 1n+g NV{l, VRef{k, sp}, VRef{j, sq}}:
      cv(g, bk, NQ{Bool.and(Nat.is_eq(k, j), cv(g, bk, NS{l, sp, sq})), l, VRef{k, sp}, VRef{j, sq}})
    case 1n+g NV{l, VLazy{e1, t1}, VLazy{e2, t2}}:
      cv(g, bk, NQ{Bool.and(same.tm(t1, t2), cv(g, bk, NE{l, e1, e2})), l, VLazy{e1, t1}, VLazy{e2, t2}})
    case 1n+g NV{l, a, b}:
      cv(g, bk, NF{l, force(bk, a), force(bk, b)})
    case 1n+g NQ{True{}, l, a, b}:
      True{}
    case 1n+g NQ{False{}, l, a, b}:
      cv(g, bk, NF{l, force(bk, a), force(bk, b)})
    case 1n+g NA{True{}, n}:
      cv(g, bk, n)
    case 1n+g NA{False{}, n}:
      False{}
    case 1n+g NL{Nil{}}:
      True{}
    case 1n+g NL{Con{NP{l, a, b}, r}}:
      cv(g, bk, NA{cv(g, bk, NV{l, a, b}), NL{r}})
    case 1n+g NE{l, Nil{}, Nil{}}:
      True{}
    case 1n+g NE{l, Con{x, r}, Con{y, s}}:
      cv(g, bk, NA{cv(g, bk, NV{l, x, y}), NE{l, r, s}})
    case 1n+g NE{l, a, b}:
      False{}
    case 1n+g NS{l, Nil{}, Nil{}}:
      True{}
    case 1n+g NS{l, Con{VArg{q, x}, r}, Con{VArg{p, y}, s}}:
      cv(g, bk, NA{cv(g, bk, NV{l, x, y}), NS{l, r, s}})
    case 1n+g NS{l, a, b}:
      False{}
    case 1n+g NF{l, VVar{k, sp}, VVar{j, sq}}:
      cv(g, bk, NA{Nat.is_eq(k, j), NS{l, sp, sq}})
    case 1n+g NF{l, VRef{k, sp}, VRef{j, sq}}:
      cv(g, bk, NA{Nat.is_eq(k, j), NS{l, sp, sq}})
    case 1n+g NF{l, VStk{a, q, x, sp}, VStk{b, p, y, sq}}:
      cv(g, bk, NA{cv(g, bk, NL{[NP{l, a, b}, NP{l, x, y}]}), NS{l, sp, sq}})
    case 1n+g NF{l, VFun{e1, S.Lam{p, b}}, VFun{e2, S.Lam{r, c}}}:
      cv(g, bk, NV{1n+l, eval(bk, Con{var(l), e1}, b), eval(bk, Con{var(l), e2}, c)})
    case 1n+g NF{l, VFun{e1, S.Prj{h}}, VFun{e2, S.Prj{i}}}:
      cv(g, bk, NV{l, eval(bk, e1, h), eval(bk, e2, i)})
    case 1n+g NF{l, VFun{e1, S.Mat{k, h, m}}, VFun{e2, S.Mat{j, i, n}}}:
      cv(g, bk, NA{Nat.is_eq(k, j), NL{[NP{l, eval(bk, e1, h), eval(bk, e2, i)}, NP{l, eval(bk, e1, m), eval(bk, e2, n)}]}})
    case 1n+g NF{l, VFun{e1, S.Efq{}}, VFun{e2, S.Efq{}}}:
      True{}
    case 1n+g NF{l, VAll{q, a, c}, VAll{p, b, d}}:
      cv(g, bk, NA{S.q.eq(q, p), NL{[NP{l, a, b}, NP{1n+l, clo(bk, c, var(l)), clo(bk, d, var(l))}]}})
    case 1n+g NF{l, VSig{q, a, c}, VSig{p, b, d}}:
      cv(g, bk, NA{S.q.eq(q, p), NL{[NP{l, a, b}, NP{1n+l, clo(bk, c, var(l)), clo(bk, d, var(l))}]}})
    case 1n+g NF{l, VTup{q, a, c}, VTup{p, b, d}}:
      cv(g, bk, NL{[NP{l, a, b}, NP{l, c, d}]})
    case 1n+g NF{l, VLab{k}, VLab{j}}:
      Nat.is_eq(k, j)
    case 1n+g NF{l, VEnu{ks}, VEnu{js}}:
      nats.eq(ks, js)
    case 1n+g NF{l, VTyp{a}, VTyp{b}}:
      cv(g, bk, NV{l, a, b})
    case 1n+g NF{l, VMin{a, c}, VMin{b, d}}:
      cv(g, bk, NL{[NP{l, a, b}, NP{l, c, d}]})
    case 1n+g NF{l, VEql{a, c, t}, VEql{b, d, u}}:
      cv(g, bk, NL{[NP{l, a, b}, NP{l, c, d}, NP{l, t, u}]})
    case 1n+g NF{l, VRfl{}, VRfl{}}:
      True{}
    case 1n+g NF{l, VRwt{e, e1, p, a, sp}, VRwt{d, e2, r, b, sq}}:
      cv(g, bk, NA{cv(g, bk, NL{[NP{l, e, d}, NP{l, a, b}, NP{2n+l, eval(bk, Con{var(1n+l), Con{var(l), e1}}, p), eval(bk, Con{var(1n+l), Con{var(l), e2}}, r)}]}), NS{l, sp, sq}})
    case 1n+g NF{l, a, b}:
      False{}

def conv(bk: BT, l: Nat, a: V, b: V) -> Bool:
  cv(2000000n, bk, NV{l, a, b})

# Fitting
# -------

# the quantity g is at least h
def qge(+f: Nat, +bk: BT, +l: Nat, g: V, h: V) -> Bool:
  match f g h:
    case 0n a b:
      False{}
    case 1n+n VLab{2n} b:
      True{}
    case 1n+n a VLab{0n}:
      True{}
    case 1n+n a VLab{1n}:
      True{}
    case 1n+n VMin{a, c} +b:
      Bool.and(qge(n, bk, l, a, b), qge(n, bk, l, c, b))
    case 1n+n +a VMin{b, c}:
      Bool.or(qge(n, bk, l, a, b), qge(n, bk, l, a, c))
    case 1n+n a b:
      conv(bk, l, a, b)

type FO is Data:
  FV{+l: Nat, +u: V, +t: V}
  FQ{+c: Bool, +l: Nat, +u: V, +t: V}
  FF{+l: Nat, +u: V, +t: V}
  FA{+c: Bool, +n: FO}

# what has type u has type t
def ft(+f: Nat, +bk: BT, op: FO) -> Bool:
  match f op:
    case 0n o:
      False{}
    case 1n+g FV{l, u, t}:
      ft(g, bk, FQ{conv(bk, l, u, t), l, u, t})
    case 1n+g FQ{True{}, l, u, t}:
      True{}
    case 1n+g FQ{False{}, l, u, t}:
      ft(g, bk, FF{l, force(bk, u), force(bk, t)})
    case 1n+g FA{True{}, n}:
      ft(g, bk, n)
    case 1n+g FA{False{}, n}:
      False{}
    case 1n+g FF{l, VTyp{a}, VTyp{b}}:
      qge(1000n, bk, l, a, b)
    case 1n+g FF{l, VEnu{ks}, VEnu{js}}:
      S.within(ks, js)
    case 1n+g FF{l, VAll{q, a, c}, VAll{p, b, d}}:
      ft(g, bk, FA{Bool.and(S.q.eq(q, p), ft(g, bk, FV{l, b, a})), FV{1n+l, clo(bk, c, var(l)), clo(bk, d, var(l))}})
    case 1n+g FF{l, u, t}:
      False{}

def fits(bk: BT, l: Nat, u: V, t: V) -> Bool:
  ft(100000n, bk, FV{l, u, t})

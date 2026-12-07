import Base
import ../../Spec.bend as S
import ../Kernel.bend as Kn
import ./Logic.bend as G
import ./Nat.bend as N
import ./Subs.bend as B
import ./Inst.bend as I
import ./Par.bend as P
import ./ParSub.bend as PS
import ./Conv.bend as K
import ./TSub.bend as X
import ./KEq.bend as E
import ./Wnf.bend as Wn
import ./KConv.bend as C

# LAW (sound), of the kernel: a book the kernel accepts is well typed
# (upstream's chk and book_check). Each of the kernel's rules
# (Kernel.bend: tc) is one of the calculus's typing rules (Spec.bend:
# Typed), with a type's weak head normal form for the type (it converts
# with it: Wnf.bend) and the kernel's tests of conversion and fitting for
# the calculus's (KConv.bend).

# What a rule's answer says: an inference, that its type is the term's;
# a check, that the term has the type asked.
def Inf(-bk: S.Book, -c: List<&2, S.Tm>, -t: S.Tm, r: Kn.KR) -> Type:
  match r:
    case Kn.KY{A}:
      S.Typed<bk, c, t, A>
    case Kn.KN{}:
      Unit

def Chk(-bk: S.Book, -c: List<&2, S.Tm>, -t: S.Tm, -A: S.Tm, r: Kn.KR) -> Type:
  match r:
    case Kn.KY{o}:
      S.Typed<bk, c, t, A>
    case Kn.KN{}:
      Unit

# What an operation's answer says. The rest of a rule says it of the
# rule's term, given what the rule found so far.
def Holds(-bk: S.Book, op: Kn.TO, r: Kn.KR) -> Type:
  match op:
    case Kn.TI{c, t}:
      Inf(bk, c, t, r)
    case Kn.TW{c, t}:
      Inf(bk, c, t, r)
    case Kn.TC{c, t, A}:
      Chk(bk, c, t, A, r)
    case Kn.TD{c, t, A}:
      Chk(bk, c, t, A, r)
    case Kn.TAp{c, q, a, x, r1}:
      Inf(bk, c, a, r1) -> Inf(bk, c, S.Ap{q, a, x}, r)
    case Kn.TLi{c, q, v, b, r1}:
      Inf(bk, c, v, r1) -> Inf(bk, c, S.Let{q, v, b}, r)
    case Kn.TLe{c, q, v, b, A, r1}:
      Inf(bk, c, v, r1) -> Chk(bk, c, S.Let{q, v, b}, A, r)
    case Kn.TLe2{c, q, v, b, A, V, rk, rb}:
      S.Typed<bk, c, v, V> -> Chk(bk, c, Kn.on2(q, V), S.T2(), rk) -> Chk(bk, V <> c, b, S.shift(A, 0n, 1n), rb) -> Chk(bk, c, S.Let{q, v, b}, A, r)
    case Kn.TRw{c, e, P0, b, A, r1}:
      Inf(bk, c, e, r1) -> Chk(bk, c, S.Rwt{e, P0, b}, A, r)
    case Kn.TEl{tk, c, q, a, i, A, d}:
      {List.get(&2, S.Tm, c, i) == d : Maybe<&2, S.Tm>} -> Chk(bk, c, S.Ap{q, a, S.Var{i}}, A, r)
    case Kn.TEn{tk, c, q, a, x, A}:
      Chk(bk, c, S.Ap{q, a, x}, A, r)
    case Kn.TEn2{c, q, a, x, A, r1}:
      Inf(bk, c, x, r1) -> Chk(bk, c, S.Ap{q, a, x}, A, r)

# Small facts
# -----------

def same.ok(a: Bool, b: Bool, e: {S.same(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      E.no({True{} == False{} : Bool}, e)
    case False{} True{}:
      E.no({False{} == True{} : Bool}, e)
    case False{} False{}:
      {==}

# k is among the labels [k]
def mem1(k: Nat) -> {S.mem([k], k) == True{} : Bool}:
  %N.eq.reflr(k) : {Bool.or(_, False{}) == True{} : Bool}
  {==}

# where the binder is +, the type's kind is Data
def when2(-bk: S.Book, -c: List<&2, S.Tm>, q: S.Q, -D: S.Tm, h: S.Typed<bk, c, Kn.on2(q, D), S.T2()>) -> S.When<S.q.eq(q, S.Q2{}), S.Typed<bk, c, D, S.T2()>>:
  match q:
    case S.Q0{}:
      S.When.not{{==}}
    case S.Q1{}:
      S.When.not{{==}}
    case S.Q2{}:
      S.When.so{h}

# a term of a type has the types that convert with it
def chk.conv(+bk: S.Book, -c: List<&2, S.Tm>, -t: S.Tm, -A: S.Tm, +A2: S.Tm, r: Kn.KR, cv: S.Conv<bk, A, A2>, h: Chk(bk, c, t, A2, r)) -> Chk(bk, c, t, A, r):
  match r:
    case Kn.KY{o}:
      S.Typed.conv{A2, h, S.Fits.conv{K.sym(bk, A, A2, cv)}}
    case Kn.KN{}:
      Unit{}

# a function type converts with itself at its domain's weak head normal
# form
def dw.ok(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +A: S.Tm) -> S.Conv<bk, A, Kn.dw(n, bk, A)>:
  match A:
    case S.All{l, y, z}:
      C.conv.plug(bk, C.AllA{l, z}, y, Kn.wnf(n, bk, y), Wn.wnf.ok(n, bk, hc, y))
    case S.Var{i}:
      K.refl(bk, S.Var{i})
    case S.Ref{r}:
      K.refl(bk, S.Ref{r})
    case S.Ann{y, z}:
      K.refl(bk, S.Ann{y, z})
    case S.Let{l, y, z}:
      K.refl(bk, S.Let{l, y, z})
    case S.Typ{y}:
      K.refl(bk, S.Typ{y})
    case S.Min{y, z}:
      K.refl(bk, S.Min{y, z})
    case S.Lam{l, y}:
      K.refl(bk, S.Lam{l, y})
    case S.Ap{l, y, z}:
      K.refl(bk, S.Ap{l, y, z})
    case S.Sig{l, y, z}:
      K.refl(bk, S.Sig{l, y, z})
    case S.Tup{l, y, z}:
      K.refl(bk, S.Tup{l, y, z})
    case S.Prj{y}:
      K.refl(bk, S.Prj{y})
    case S.Enu{ks}:
      K.refl(bk, S.Enu{ks})
    case S.Lab{l}:
      K.refl(bk, S.Lab{l})
    case S.Mat{l, y, z}:
      K.refl(bk, S.Mat{l, y, z})
    case S.Efq{}:
      K.refl(bk, S.Efq{})
    case S.Eql{y, z, o}:
      K.refl(bk, S.Eql{y, z, o})
    case S.Rfl{}:
      K.refl(bk, S.Rfl{})
    case S.Rwt{y, z, o}:
      K.refl(bk, S.Rwt{y, z, o})

def dwn.ok(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +A: S.Tm) -> S.Conv<bk, A, Kn.dw(n, bk, Kn.wnf(n, bk, A))>:
  K.trans(bk, A, Kn.wnf(n, bk, A), Kn.dw(n, bk, Kn.wnf(n, bk, A)), Wn.wnf.ok(n, bk, hc, A), dw.ok(n, bk, hc, Kn.wnf(n, bk, A)))

# The rules that infer
# --------------------

def var.ok(-bk: S.Book, -c: List<&2, S.Tm>, +i: Nat, d: Maybe<&2, S.Tm>, ed: {List.get(&2, S.Tm, c, i) == d : Maybe<&2, S.Tm>}) -> Inf(bk, c, S.Var{i}, Kn.var.ty(d, i)):
  match d:
    case Some{D}:
      S.Typed.var{i, D, ed, {==}, {==}}
    case None{}:
      Unit{}

# a def's type is closed: itself under the substitution of nothing
def ref.ok(-bk: S.Book, -c: List<&2, S.Tm>, +k: Nat, d: Maybe<&2, S.Def>, ed: {List.get(&2, S.Def, bk, k) == d : Maybe<&2, S.Def>}) -> Inf(bk, c, S.Ref{k}, Kn.ref.ty(d)):
  match d:
    case Some{S.Def{+D, +v}}:
      S.Typed.ref{k, D, v, S.Sb{[], 0n}, ed, {==}, Equal.sym(S.Tm, S.sub(D, S.Sb{[], 0n}), D, B.sid(D, 0n))}
    case None{}:
      Unit{}

def ann.ok(-bk: S.Book, -c: List<&2, S.Tm>, +x: S.Tm, -A: S.Tm, r1: Kn.KR, r2: Kn.KR, h1: Chk(bk, c, A, S.T1(), r1), h2: Chk(bk, c, x, A, r2)) -> Inf(bk, c, S.Ann{x, A}, Kn.both(r1, r2, A)):
  match r1 r2:
    case Kn.KY{o1} Kn.KY{o2}:
      S.Typed.ann{x, h1, h2, {==}}
    case Kn.KY{o1} Kn.KN{}:
      Unit{}
    case Kn.KN{} r:
      Unit{}

def typ.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Tm, r1: Kn.KR, h1: Chk(bk, c, q, S.Enu{S.QS()}, r1)) -> Inf(bk, c, S.Typ{q}, Kn.both(r1, Kn.KY{S.Rfl{}}, S.T1())):
  match r1:
    case Kn.KY{o1}:
      S.Typed.typ{q, h1, {==}, {==}}
    case Kn.KN{}:
      Unit{}

def min.ok(-bk: S.Book, -c: List<&2, S.Tm>, +a: S.Tm, +b: S.Tm, r1: Kn.KR, r2: Kn.KR, h1: Chk(bk, c, a, S.Enu{S.QS()}, r1), h2: Chk(bk, c, b, S.Enu{S.QS()}, r2)) -> Inf(bk, c, S.Min{a, b}, Kn.both(r1, r2, S.Enu{S.QS()})):
  match r1 r2:
    case Kn.KY{o1} Kn.KY{o2}:
      S.Typed.min{a, b, h1, h2, {==}, {==}}
    case Kn.KY{o1} Kn.KN{}:
      Unit{}
    case Kn.KN{} r:
      Unit{}

def all.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +A: S.Tm, +B0: S.Tm, r1: Kn.KR, r2: Kn.KR, h1: Chk(bk, c, A, S.kindof(q, S.T1()), r1), h2: Chk(bk, A <> c, B0, S.T1(), r2)) -> Inf(bk, c, S.All{q, A, B0}, Kn.both(r1, r2, S.T1())):
  match r1 r2:
    case Kn.KY{o1} Kn.KY{o2}:
      S.Typed.all{q, A, B0, h1, h2, {==}, {==}}
    case Kn.KY{o1} Kn.KN{}:
      Unit{}
    case Kn.KN{} r:
      Unit{}

# a pair of two terms has the pair type of their types
def tup.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +a: S.Tm, +b: S.Tm, r1: Kn.KR, r2: Kn.KR, h1: Inf(bk, c, a, r1), h2: Inf(bk, c, b, r2)) -> Inf(bk, c, S.Tup{q, a, b}, Kn.tup.ty(q, r1, r2)):
  match r1 r2:
    case Kn.KY{+U} Kn.KY{+Y}:
      S.Typed.tup{q, a, b, U, S.shift(Y, 0n, 1n), h1,
        (%Equal.sym(S.Tm, I.ish.l(Y, 0n, a), Y, I.ish(Y, 0n, a)) : S.Typed<bk, c, b, _>; h2), {==}, {==}}
    case Kn.KY{U} Kn.KN{}:
      Unit{}
    case Kn.KN{} r:
      Unit{}

def eql.ok(-bk: S.Book, -c: List<&2, S.Tm>, +a: S.Tm, +b: S.Tm, +A: S.Tm, r1: Kn.KR, r2: Kn.KR, r3: Kn.KR, h1: Chk(bk, c, A, S.T1(), r1), h2: Chk(bk, c, a, A, r2), h3: Chk(bk, c, b, A, r3)) -> Inf(bk, c, S.Eql{a, b, A}, Kn.both3(r1, r2, r3, S.T2())):
  match r1 r2 r3:
    case Kn.KY{o1} Kn.KY{o2} Kn.KY{o3}:
      S.Typed.eql{a, b, A, h1, h2, h3, {==}, {==}}
    case Kn.KY{o1} Kn.KY{o2} Kn.KN{}:
      Unit{}
    case Kn.KY{o1} Kn.KN{} r:
      Unit{}
    case Kn.KN{} r s:
      Unit{}

# an inferred type's weak head normal form is a type of the term
def wn.ok(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, -c: List<&2, S.Tm>, -t: S.Tm, r: Kn.KR, h: Inf(bk, c, t, r)) -> Inf(bk, c, t, Kn.wn(n, bk, r)):
  match r:
    case Kn.KY{+U}:
      S.Typed.conv{U, h, S.Fits.conv{Wn.wnf.ok(n, bk, hc, U)}}
    case Kn.KN{}:
      Unit{}

# a type at an argument converts with it at the argument annotated
def argif.conv(-bk: S.Book, +B0: S.Tm, +x: S.Tm, +A: S.Tm, c: Bool) -> S.Conv<bk, S.inst(B0, x), S.inst(B0, Kn.arg.if(c, x, A))>:
  match c:
    case True{}:
      K.sym(bk, S.inst(B0, S.Ann{x, A}), S.inst(B0, x), P.conv(bk, S.inst(B0, S.Ann{x, A}), S.inst(B0, x),
        PS.inst(bk, B0, B0, S.Ann{x, A}, x, P.refl(bk, B0), S.Par.unann{x, x, A, P.refl(bk, x), {==}, {==}})))
    case False{}:
      K.refl(bk, S.inst(B0, x))

def ap.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +a: S.Tm, +x: S.Tm, +p: S.Q, +A: S.Tm, +B0: S.Tm, c0: Bool, e0: {S.q.eq(p, q) == c0 : Bool}, r2: Kn.KR, h1: S.Typed<bk, c, a, S.All{p, A, B0}>, h2: Chk(bk, c, x, A, r2)) -> Inf(bk, c, S.Ap{q, a, x}, Kn.ap.out(c0, r2, S.inst(B0, Kn.arg(x, A)))):
  match c0 r2:
    case True{} Kn.KY{o}:
      S.Typed.conv{S.inst(B0, x),
        S.Typed.ap{q, a, x, A, B0, (%E.qeq(p, q, e0) : S.Typed<bk, c, a, S.All{_, A, B0}>; h1), h2, {==}, {==}},
        S.Fits.conv{argif.conv(bk, B0, x, A, S.takes(x))}}
    case True{} Kn.KN{}:
      Unit{}
    case False{} r:
      Unit{}

# a let's body, typed with a variable for the value, is typed at the
# value
def leti.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +v: S.Tm, +b: S.Tm, +V: S.Tm, rk: Kn.KR, rb: Kn.KR, +h1: S.Typed<bk, c, v, V>, hk: Chk(bk, c, Kn.on2(q, V), S.T2(), rk), hb: Inf(bk, V <> c, b, rb)) -> Inf(bk, c, S.Let{q, v, b}, Kn.let.ty(rk, rb, v)):
  match rk rb:
    case Kn.KY{k} Kn.KY{+Y}:
      S.Typed.let{q, v, b, V, h1, when2(bk, c, q, V, hk), X.inst(bk, c, b, Y, v, V, hb, h1), {==}}
    case Kn.KY{k} Kn.KN{}:
      Unit{}
    case Kn.KN{} r:
      Unit{}

# The rules that check
# --------------------

def fb2(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, -c: List<&2, S.Tm>, -t: S.Tm, +U: S.Tm, +A: S.Tm, cb: Bool, ecb: {Kn.cv(n, bk, Kn.FT{U, A}) == cb : Bool}, h: S.Typed<bk, c, t, U>) -> Chk(bk, c, t, A, Kn.yes(cb)):
  match cb:
    case True{}:
      S.Typed.conv{U, h, C.fits.ok(n, bk, hc, U, A, ecb)}
    case False{}:
      Unit{}

# a term whose inferred type fits the type asked has it
def fb.ok(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, -c: List<&2, S.Tm>, -t: S.Tm, +A: S.Tm, r: Kn.KR, h: Inf(bk, c, t, r)) -> Chk(bk, c, t, A, Kn.fb(n, bk, r, A)):
  match r:
    case Kn.KY{+U}:
      fb2(n, bk, hc, c, t, U, A, Kn.cv(n, bk, Kn.FT{U, A}), {==}, h)
    case Kn.KN{}:
      Unit{}

def lam.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +b: S.Tm, +p: S.Q, +D: S.Tm, +B0: S.Tm, c0: Bool, e0: {S.same(S.q.live(p), S.q.live(q)) == c0 : Bool}, r1: Kn.KR, r2: Kn.KR, h1: Chk(bk, c, Kn.on2(q, D), S.T2(), r1), h2: Chk(bk, D <> c, b, B0, r2)) -> Chk(bk, c, S.Lam{q, b}, S.All{p, D, B0}, Kn.and3(c0, r1, r2)):
  match c0 r1 r2:
    case True{} Kn.KY{o1} Kn.KY{o2}:
      S.Typed.lam{p, q, D, B0, b, same.ok(S.q.live(p), S.q.live(q), e0), when2(bk, c, q, D, h1), h2, {==}, {==}}
    case True{} Kn.KY{o1} Kn.KN{}:
      Unit{}
    case True{} Kn.KN{} r:
      Unit{}
    case False{} r s:
      Unit{}

def sig.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +D: S.Tm, +B0: S.Tm, +k: S.Tm, r1: Kn.KR, r2: Kn.KR, h1: Chk(bk, c, D, S.kindof(q, S.Typ{k}), r1), h2: Chk(bk, D <> c, B0, S.Typ{S.shift(k, 0n, 1n)}, r2)) -> Chk(bk, c, S.Sig{q, D, B0}, S.Typ{k}, Kn.both(r1, r2, S.Rfl{})):
  match r1 r2:
    case Kn.KY{o1} Kn.KY{o2}:
      S.Typed.sig{q, D, B0, k, h1, h2, {==}, {==}}
    case Kn.KY{o1} Kn.KN{}:
      Unit{}
    case Kn.KN{} r:
      Unit{}

def tupc.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +a: S.Tm, +b: S.Tm, +p: S.Q, +D: S.Tm, +B0: S.Tm, c0: Bool, e0: {S.q.eq(p, q) == c0 : Bool}, r1: Kn.KR, r2: Kn.KR, h1: Chk(bk, c, a, D, r1), h2: Chk(bk, c, b, S.inst(B0, a), r2)) -> Chk(bk, c, S.Tup{q, a, b}, S.Sig{p, D, B0}, Kn.and3(c0, r1, r2)):
  match c0 r1 r2:
    case True{} Kn.KY{o1} Kn.KY{o2}:
      %Equal.sym(S.Q, p, q, E.qeq(p, q, e0)) : S.Typed<bk, c, S.Tup{q, a, b}, S.Sig{_, D, B0}>
      S.Typed.tup{q, a, b, D, B0, h1, h2, {==}, {==}}
    case True{} Kn.KY{o1} Kn.KN{}:
      Unit{}
    case True{} Kn.KN{} r:
      Unit{}
    case False{} r s:
      Unit{}

def lab.ok(-bk: S.Book, -c: List<&2, S.Tm>, +k: Nat, +ks: List<&2, Nat>, c0: Bool, e0: {S.mem(ks, k) == c0 : Bool}) -> Chk(bk, c, S.Lab{k}, S.Enu{ks}, Kn.yes(c0)):
  match c0:
    case True{}:
      S.Typed.lab{k, ks, e0, {==}, {==}}
    case False{}:
      Unit{}

def prj.ok(-bk: S.Book, -c: List<&2, S.Tm>, +h: S.Tm, +q: S.Q, +r: S.Q, +D: S.Tm, +B0: S.Tm, +P0: S.Tm, c0: Bool, e0: {S.q.live(q) == c0 : Bool}, r1: Kn.KR, h1: Chk(bk, c, h, S.All{S.q.fld(r, q), D, S.All{q, B0, S.sub(P0, S.sb.tup(r))}}, r1)) -> Chk(bk, c, S.Prj{h}, S.All{q, S.Sig{r, D, B0}, P0}, Kn.and3(c0, r1, Kn.KY{S.Rfl{}})):
  match c0 r1:
    case True{} Kn.KY{o1}:
      S.Typed.prj{q, r, h, D, B0, P0, e0, h1, {==}, {==}}
    case True{} Kn.KN{}:
      Unit{}
    case False{} s:
      Unit{}

def mat.ok(-bk: S.Book, -c: List<&2, S.Tm>, +k: Nat, +h: S.Tm, +m: S.Tm, +q: S.Q, +ks: List<&2, Nat>, +P0: S.Tm, c0: Bool, +e0: {Bool.and(S.q.live(q), S.mem(ks, k)) == c0 : Bool}, r1: Kn.KR, r2: Kn.KR, h1: Chk(bk, c, h, S.inst(P0, S.Lab{k}), r1), h2: Chk(bk, c, m, S.All{q, S.Enu{S.del(ks, k)}, P0}, r2)) -> Chk(bk, c, S.Mat{k, h, m}, S.All{q, S.Enu{ks}, P0}, Kn.and3(c0, r1, r2)):
  match c0 r1 r2:
    case True{} Kn.KY{o1} Kn.KY{o2}:
      S.Typed.mat{q, k, ks, h, m, P0, G.and.l(S.q.live(q), S.mem(ks, k), e0), G.and.r(S.q.live(q), S.mem(ks, k), e0), h1, h2, {==}, {==}}
    case True{} Kn.KY{o1} Kn.KN{}:
      Unit{}
    case True{} Kn.KN{} s:
      Unit{}
    case False{} s u:
      Unit{}

def efq.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +P0: S.Tm, c0: Bool, e0: {S.q.live(q) == c0 : Bool}) -> Chk(bk, c, S.Efq{}, S.All{q, S.Enu{[]}, P0}, Kn.yes(c0)):
  match c0:
    case True{}:
      S.Typed.efq{q, P0, e0, {==}, {==}}
    case False{}:
      Unit{}

def rfl.ok(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, -c: List<&2, S.Tm>, +a: S.Tm, +b: S.Tm, +A: S.Tm, c0: Bool, e0: {Kn.cv(n, bk, Kn.CV{a, b}) == c0 : Bool}) -> Chk(bk, c, S.Rfl{}, S.Eql{a, b, A}, Kn.yes(c0)):
  match c0:
    case True{}:
      S.Typed.rfl{a, b, A, C.conv.ok(n, bk, hc, a, b, e0), {==}, {==}}
    case False{}:
      Unit{}

# a let, its body checked with a variable for the value: the type asked
# does not name the variable, so it is the type at the value
def leta.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +v: S.Tm, +b: S.Tm, +A: S.Tm, +V: S.Tm, +h1: S.Typed<bk, c, v, V>, hk: S.Typed<bk, c, Kn.on2(q, V), S.T2()>, hb: S.Typed<bk, V <> c, b, S.shift(A, 0n, 1n)>) -> S.Typed<bk, c, S.Let{q, v, b}, A>:
  S.Typed.let{q, v, b, V, h1, when2(bk, c, q, V, hk),
    (%I.ish(A, 0n, v) : S.Typed<bk, c, S.inst(b, v), _>; X.inst(bk, c, b, S.shift(A, 0n, 1n), v, V, hb, h1)), {==}}

# a let, its body checked with the value put for the variable
def letb.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +v: S.Tm, +b: S.Tm, -A: S.Tm, +V: S.Tm, r: Kn.KR, h1: S.Typed<bk, c, v, V>, hk: S.Typed<bk, c, Kn.on2(q, V), S.T2()>, hi: Chk(bk, c, S.inst(b, v), A, r)) -> Chk(bk, c, S.Let{q, v, b}, A, r):
  match r:
    case Kn.KY{o}:
      S.Typed.let{q, v, b, V, h1, when2(bk, c, q, V, hk), hi, {==}}
    case Kn.KN{}:
      Unit{}

def rwt.ok(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, -c: List<&2, S.Tm>, +e: S.Tm, +P0: S.Tm, +b: S.Tm, +A: S.Tm, +x: S.Tm, +y: S.Tm, +X0: S.Tm, c0: Bool, e0: {Kn.cv(n, bk, Kn.FT{S.inst(S.inst(P0, S.shift(e, 0n, 1n)), y), A}) == c0 : Bool}, r1: Kn.KR, r2: Kn.KR, h1: S.Typed<bk, c, e, S.Eql{x, y, X0}>, hp: Chk(bk, S.Eql{S.shift(x, 0n, 1n), S.Var{0n}, S.shift(X0, 0n, 1n)} <> X0 <> c, P0, S.T1(), r1), hb: Chk(bk, c, b, S.inst(S.inst(P0, S.Rfl{}), x), r2)) -> Chk(bk, c, S.Rwt{e, P0, b}, A, Kn.and3(c0, r1, r2)):
  match c0 r1 r2:
    case True{} Kn.KY{o1} Kn.KY{o2}:
      S.Typed.rwt{e, P0, b, x, y, X0, h1, hp, C.fits.ok(n, bk, hc, S.inst(S.inst(P0, S.shift(e, 0n, 1n)), y), A, e0), hb, {==}}
    case True{} Kn.KY{o1} Kn.KN{}:
      Unit{}
    case True{} Kn.KN{} s:
      Unit{}
    case False{} s u:
      Unit{}

# A tree on a variable: the tree at the type asked, the variable drawn
# out of it; the kernel tests that putting it back gives the type.
def el.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +a: S.Tm, +i: Nat, +A: S.Tm, +D: S.Tm, ed: {List.get(&2, S.Tm, c, i) == Some{D} : Maybe<&2, S.Tm>}, c0: Bool, e0: {Kn.teq(S.inst(S.sub(A, Kn.pick(i)), S.Var{i}), A) == c0 : Bool}, r1: Kn.KR, h1: Chk(bk, c, a, S.All{q, S.shift(D, 0n, 1n+i), S.sub(A, Kn.pick(i))}, r1)) -> Chk(bk, c, S.Ap{q, a, S.Var{i}}, A, Kn.and3(c0, r1, Kn.KY{S.Rfl{}})):
  match c0 r1:
    case True{} Kn.KY{o1}:
      %E.teq.ok(S.inst(S.sub(A, Kn.pick(i)), S.Var{i}), A, e0) : S.Typed<bk, c, S.Ap{q, a, S.Var{i}}, _>
      S.Typed.ap{q, a, S.Var{i}, S.shift(D, 0n, 1n+i), S.sub(A, Kn.pick(i)), h1, S.Typed.var{i, D, ed, {==}, {==}}, {==}, {==}}
    case True{} Kn.KN{}:
      Unit{}
    case False{} s:
      Unit{}

# A tree on another term: the tree at the function type from the term's
# type to the type asked, which does not name the function's variable.
def en.ok(-bk: S.Book, -c: List<&2, S.Tm>, +q: S.Q, +a: S.Tm, +x: S.Tm, +A: S.Tm, +X0: S.Tm, r1: Kn.KR, h1: S.Typed<bk, c, x, X0>, hf: Chk(bk, c, a, S.All{q, X0, S.shift(A, 0n, 1n)}, r1)) -> Chk(bk, c, S.Ap{q, a, x}, A, Kn.both(r1, Kn.KY{S.Rfl{}}, S.Rfl{})):
  match r1:
    case Kn.KY{o1}:
      %I.ish(A, 0n, x) : S.Typed<bk, c, S.Ap{q, a, x}, _>
      S.Typed.ap{q, a, x, X0, S.shift(A, 0n, 1n), hf, h1, {==}, {==}}
    case Kn.KN{}:
      Unit{}

# The rules
# ---------

# What an operation answers holds: by induction on the steps it may
# take.
def tc.ok(+f: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +op: Kn.TO) -> Holds(bk, op, Kn.tc(f, bk, op)):
  match f op:
    case 0n Kn.TI{c, t}:
      Unit{}
    case 0n Kn.TW{c, t}:
      Unit{}
    case 0n Kn.TC{c, t, A}:
      Unit{}
    case 0n Kn.TD{c, t, A}:
      Unit{}
    case 0n Kn.TAp{c, q, a, x, r1}:
      h1 => Unit{}
    case 0n Kn.TLi{c, q, v, b, r1}:
      h1 => Unit{}
    case 0n Kn.TLe{c, q, v, b, A, r1}:
      h1 => Unit{}
    case 0n Kn.TLe2{c, q, v, b, A, V, rk, rb}:
      h1 => hk => hb => Unit{}
    case 0n Kn.TRw{c, e, P0, b, A, r1}:
      h1 => Unit{}
    case 0n Kn.TEl{tk, c, q, a, i, A, d}:
      ed => Unit{}
    case 0n Kn.TEn{tk, c, q, a, x, A}:
      Unit{}
    case 0n Kn.TEn2{c, q, a, x, A, r1}:
      h1 => Unit{}
    case 1n+g Kn.TI{c, S.Var{i}}:
      var.ok(bk, c, i, List.get(&2, S.Tm, c, i), {==})
    case 1n+g Kn.TI{c, S.Ref{k}}:
      ref.ok(bk, c, k, List.get(&2, S.Def, bk, k), {==})
    case 1n+g Kn.TI{c, S.Ann{x, A}}:
      ann.ok(bk, c, x, A, Kn.tc(g, bk, Kn.TC{c, A, S.T1()}), Kn.tc(g, bk, Kn.TC{c, x, A}), tc.ok(g, bk, hc, Kn.TC{c, A, S.T1()}), tc.ok(g, bk, hc, Kn.TC{c, x, A}))
    case 1n+g Kn.TI{c, S.Typ{q}}:
      typ.ok(bk, c, q, Kn.tc(g, bk, Kn.TC{c, q, S.Enu{S.QS()}}), tc.ok(g, bk, hc, Kn.TC{c, q, S.Enu{S.QS()}}))
    case 1n+g Kn.TI{c, S.Min{a, b}}:
      min.ok(bk, c, a, b, Kn.tc(g, bk, Kn.TC{c, a, S.Enu{S.QS()}}), Kn.tc(g, bk, Kn.TC{c, b, S.Enu{S.QS()}}), tc.ok(g, bk, hc, Kn.TC{c, a, S.Enu{S.QS()}}), tc.ok(g, bk, hc, Kn.TC{c, b, S.Enu{S.QS()}}))
    case 1n+g Kn.TI{c, S.All{q, A, B0}}:
      all.ok(bk, c, q, A, B0, Kn.tc(g, bk, Kn.TC{c, A, S.kindof(q, S.T1())}), Kn.tc(g, bk, Kn.TC{A <> c, B0, S.T1()}), tc.ok(g, bk, hc, Kn.TC{c, A, S.kindof(q, S.T1())}), tc.ok(g, bk, hc, Kn.TC{A <> c, B0, S.T1()}))
    case 1n+g Kn.TI{c, S.Ap{q, a, x}}:
      tc.ok(g, bk, hc, Kn.TAp{c, q, a, x, Kn.tc(g, bk, Kn.TW{c, a})})(tc.ok(g, bk, hc, Kn.TW{c, a}))
    case 1n+g Kn.TI{c, S.Tup{q, a, b}}:
      tup.ok(bk, c, q, a, b, Kn.tc(g, bk, Kn.TI{c, a}), Kn.tc(g, bk, Kn.TI{c, b}), tc.ok(g, bk, hc, Kn.TI{c, a}), tc.ok(g, bk, hc, Kn.TI{c, b}))
    case 1n+g Kn.TI{c, S.Lab{k}}:
      S.Typed.lab{k, [k], mem1(k), {==}, {==}}
    case 1n+g Kn.TI{c, S.Let{q, v, b}}:
      tc.ok(g, bk, hc, Kn.TLi{c, q, v, b, Kn.tc(g, bk, Kn.TI{c, v})})(tc.ok(g, bk, hc, Kn.TI{c, v}))
    case 1n+g Kn.TI{c, S.Enu{ks}}:
      S.Typed.enu{ks, {==}, {==}}
    case 1n+g Kn.TI{c, S.Eql{a, b, A}}:
      eql.ok(bk, c, a, b, A, Kn.tc(g, bk, Kn.TC{c, A, S.T1()}), Kn.tc(g, bk, Kn.TC{c, a, A}), Kn.tc(g, bk, Kn.TC{c, b, A}), tc.ok(g, bk, hc, Kn.TC{c, A, S.T1()}), tc.ok(g, bk, hc, Kn.TC{c, a, A}), tc.ok(g, bk, hc, Kn.TC{c, b, A}))
    case 1n+g Kn.TI{c, S.Lam{l, y}}:
      Unit{}
    case 1n+g Kn.TI{c, S.Sig{l, y, z}}:
      Unit{}
    case 1n+g Kn.TI{c, S.Prj{y}}:
      Unit{}
    case 1n+g Kn.TI{c, S.Mat{l, y, z}}:
      Unit{}
    case 1n+g Kn.TI{c, S.Efq{}}:
      Unit{}
    case 1n+g Kn.TI{c, S.Rfl{}}:
      Unit{}
    case 1n+g Kn.TI{c, S.Rwt{y, z, o}}:
      Unit{}
    case 1n+g Kn.TW{c, t}:
      wn.ok(g, bk, hc, c, t, Kn.tc(g, bk, Kn.TI{c, t}), tc.ok(g, bk, hc, Kn.TI{c, t}))
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.All{p, A, B0}}}:
      h1 => ap.ok(bk, c, q, a, x, p, A, B0, S.q.eq(p, q), {==}, Kn.tc(g, bk, Kn.TC{c, x, A}), h1, tc.ok(g, bk, hc, Kn.TC{c, x, A}))
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Var{i}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Ref{r}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Ann{y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Let{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Typ{y}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Min{y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Lam{l, y}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Ap{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Sig{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Tup{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Prj{y}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Enu{ks}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Lab{l}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Mat{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Efq{}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Eql{y, z, o}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Rfl{}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KY{S.Rwt{y, z, o}}}:
      h1 => Unit{}
    case 1n+g Kn.TAp{c, q, a, x, Kn.KN{}}:
      h1 => Unit{}
    case 1n+g Kn.TC{c, S.Let{q, v, b}, A}:
      tc.ok(g, bk, hc, Kn.TLe{c, q, v, b, A, Kn.tc(g, bk, Kn.TI{c, v})})(tc.ok(g, bk, hc, Kn.TI{c, v}))
    case 1n+g Kn.TC{c, S.Lam{q, b}, A}:
      chk.conv(bk, c, S.Lam{q, b}, A, Kn.wnf(g, bk, A), Kn.tc(g, bk, Kn.TD{c, S.Lam{q, b}, Kn.wnf(g, bk, A)}), Wn.wnf.ok(g, bk, hc, A), tc.ok(g, bk, hc, Kn.TD{c, S.Lam{q, b}, Kn.wnf(g, bk, A)}))
    case 1n+g Kn.TC{c, S.Sig{q, D, B0}, A}:
      chk.conv(bk, c, S.Sig{q, D, B0}, A, Kn.wnf(g, bk, A), Kn.tc(g, bk, Kn.TD{c, S.Sig{q, D, B0}, Kn.wnf(g, bk, A)}), Wn.wnf.ok(g, bk, hc, A), tc.ok(g, bk, hc, Kn.TD{c, S.Sig{q, D, B0}, Kn.wnf(g, bk, A)}))
    case 1n+g Kn.TC{c, S.Tup{q, a, b}, A}:
      chk.conv(bk, c, S.Tup{q, a, b}, A, Kn.wnf(g, bk, A), Kn.tc(g, bk, Kn.TD{c, S.Tup{q, a, b}, Kn.wnf(g, bk, A)}), Wn.wnf.ok(g, bk, hc, A), tc.ok(g, bk, hc, Kn.TD{c, S.Tup{q, a, b}, Kn.wnf(g, bk, A)}))
    case 1n+g Kn.TC{c, S.Lab{k}, A}:
      chk.conv(bk, c, S.Lab{k}, A, Kn.wnf(g, bk, A), Kn.tc(g, bk, Kn.TD{c, S.Lab{k}, Kn.wnf(g, bk, A)}), Wn.wnf.ok(g, bk, hc, A), tc.ok(g, bk, hc, Kn.TD{c, S.Lab{k}, Kn.wnf(g, bk, A)}))
    case 1n+g Kn.TC{c, S.Rfl{}, A}:
      chk.conv(bk, c, S.Rfl{}, A, Kn.wnf(g, bk, A), Kn.tc(g, bk, Kn.TD{c, S.Rfl{}, Kn.wnf(g, bk, A)}), Wn.wnf.ok(g, bk, hc, A), tc.ok(g, bk, hc, Kn.TD{c, S.Rfl{}, Kn.wnf(g, bk, A)}))
    case 1n+g Kn.TC{c, S.Prj{h}, A}:
      chk.conv(bk, c, S.Prj{h}, A, Kn.dw(g, bk, Kn.wnf(g, bk, A)), Kn.tc(g, bk, Kn.TD{c, S.Prj{h}, Kn.dw(g, bk, Kn.wnf(g, bk, A))}), dwn.ok(g, bk, hc, A), tc.ok(g, bk, hc, Kn.TD{c, S.Prj{h}, Kn.dw(g, bk, Kn.wnf(g, bk, A))}))
    case 1n+g Kn.TC{c, S.Mat{k, h, m}, A}:
      chk.conv(bk, c, S.Mat{k, h, m}, A, Kn.dw(g, bk, Kn.wnf(g, bk, A)), Kn.tc(g, bk, Kn.TD{c, S.Mat{k, h, m}, Kn.dw(g, bk, Kn.wnf(g, bk, A))}), dwn.ok(g, bk, hc, A), tc.ok(g, bk, hc, Kn.TD{c, S.Mat{k, h, m}, Kn.dw(g, bk, Kn.wnf(g, bk, A))}))
    case 1n+g Kn.TC{c, S.Efq{}, A}:
      chk.conv(bk, c, S.Efq{}, A, Kn.dw(g, bk, Kn.wnf(g, bk, A)), Kn.tc(g, bk, Kn.TD{c, S.Efq{}, Kn.dw(g, bk, Kn.wnf(g, bk, A))}), dwn.ok(g, bk, hc, A), tc.ok(g, bk, hc, Kn.TD{c, S.Efq{}, Kn.dw(g, bk, Kn.wnf(g, bk, A))}))
    case 1n+g Kn.TC{c, S.Rwt{e, P0, b}, A}:
      tc.ok(g, bk, hc, Kn.TRw{c, e, P0, b, A, Kn.tc(g, bk, Kn.TW{c, e})})(tc.ok(g, bk, hc, Kn.TW{c, e}))
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Var{i}}, A}:
      tc.ok(g, bk, hc, Kn.TEl{S.takes(S.head(a)), c, q, a, i, A, List.get(&2, S.Tm, c, i)})({==})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Ref{r}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Ref{r}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Ann{y, z}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Ann{y, z}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Let{l, y, z}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Let{l, y, z}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Typ{y}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Typ{y}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Min{y, z}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Min{y, z}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.All{l, y, z}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.All{l, y, z}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Lam{l, y}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Lam{l, y}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Ap{l, y, z}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Ap{l, y, z}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Sig{l, y, z}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Sig{l, y, z}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Tup{l, y, z}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Tup{l, y, z}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Prj{y}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Prj{y}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Enu{ks}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Enu{ks}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Lab{l}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Lab{l}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Mat{l, y, z}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Mat{l, y, z}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Efq{}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Efq{}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Eql{y, z, o}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Eql{y, z, o}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Rfl{}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Rfl{}, A})
    case 1n+g Kn.TC{c, S.Ap{q, a, S.Rwt{y, z, o}}, A}:
      tc.ok(g, bk, hc, Kn.TEn{S.takes(S.head(a)), c, q, a, S.Rwt{y, z, o}, A})
    case 1n+g Kn.TC{c, S.Var{i}, A}:
      fb.ok(g, bk, hc, c, S.Var{i}, A, Kn.tc(g, bk, Kn.TI{c, S.Var{i}}), tc.ok(g, bk, hc, Kn.TI{c, S.Var{i}}))
    case 1n+g Kn.TC{c, S.Ref{r}, A}:
      fb.ok(g, bk, hc, c, S.Ref{r}, A, Kn.tc(g, bk, Kn.TI{c, S.Ref{r}}), tc.ok(g, bk, hc, Kn.TI{c, S.Ref{r}}))
    case 1n+g Kn.TC{c, S.Ann{y, z}, A}:
      fb.ok(g, bk, hc, c, S.Ann{y, z}, A, Kn.tc(g, bk, Kn.TI{c, S.Ann{y, z}}), tc.ok(g, bk, hc, Kn.TI{c, S.Ann{y, z}}))
    case 1n+g Kn.TC{c, S.Typ{y}, A}:
      fb.ok(g, bk, hc, c, S.Typ{y}, A, Kn.tc(g, bk, Kn.TI{c, S.Typ{y}}), tc.ok(g, bk, hc, Kn.TI{c, S.Typ{y}}))
    case 1n+g Kn.TC{c, S.Min{y, z}, A}:
      fb.ok(g, bk, hc, c, S.Min{y, z}, A, Kn.tc(g, bk, Kn.TI{c, S.Min{y, z}}), tc.ok(g, bk, hc, Kn.TI{c, S.Min{y, z}}))
    case 1n+g Kn.TC{c, S.All{l, y, z}, A}:
      fb.ok(g, bk, hc, c, S.All{l, y, z}, A, Kn.tc(g, bk, Kn.TI{c, S.All{l, y, z}}), tc.ok(g, bk, hc, Kn.TI{c, S.All{l, y, z}}))
    case 1n+g Kn.TC{c, S.Enu{ks}, A}:
      fb.ok(g, bk, hc, c, S.Enu{ks}, A, Kn.tc(g, bk, Kn.TI{c, S.Enu{ks}}), tc.ok(g, bk, hc, Kn.TI{c, S.Enu{ks}}))
    case 1n+g Kn.TC{c, S.Eql{y, z, o}, A}:
      fb.ok(g, bk, hc, c, S.Eql{y, z, o}, A, Kn.tc(g, bk, Kn.TI{c, S.Eql{y, z, o}}), tc.ok(g, bk, hc, Kn.TI{c, S.Eql{y, z, o}}))
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.All{p, D, B0}}:
      lam.ok(bk, c, q, b, p, D, B0, S.same(S.q.live(p), S.q.live(q)), {==}, Kn.tc(g, bk, Kn.TC{c, Kn.on2(q, D), S.T2()}), Kn.tc(g, bk, Kn.TC{D <> c, b, B0}), tc.ok(g, bk, hc, Kn.TC{c, Kn.on2(q, D), S.T2()}), tc.ok(g, bk, hc, Kn.TC{D <> c, b, B0}))
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Var{i2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Ref{r2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Ann{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Let{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Typ{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Min{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Lam{l2, y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Ap{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Sig{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Tup{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Prj{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Enu{ks2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Lab{l2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Mat{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Efq{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Eql{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Rfl{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lam{q, b}, S.Rwt{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Typ{k}}:
      sig.ok(bk, c, q, D, B0, k, Kn.tc(g, bk, Kn.TC{c, D, S.kindof(q, S.Typ{k})}), Kn.tc(g, bk, Kn.TC{D <> c, B0, S.Typ{S.shift(k, 0n, 1n)}}), tc.ok(g, bk, hc, Kn.TC{c, D, S.kindof(q, S.Typ{k})}), tc.ok(g, bk, hc, Kn.TC{D <> c, B0, S.Typ{S.shift(k, 0n, 1n)}}))
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Var{i2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Ref{r2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Ann{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Let{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Min{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.All{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Lam{l2, y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Ap{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Sig{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Tup{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Prj{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Enu{ks2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Lab{l2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Mat{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Efq{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Eql{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Rfl{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Sig{q, D, B0}, S.Rwt{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Sig{p, D, B0}}:
      tupc.ok(bk, c, q, a, b, p, D, B0, S.q.eq(p, q), {==}, Kn.tc(g, bk, Kn.TC{c, a, D}), Kn.tc(g, bk, Kn.TC{c, b, S.inst(B0, a)}), tc.ok(g, bk, hc, Kn.TC{c, a, D}), tc.ok(g, bk, hc, Kn.TC{c, b, S.inst(B0, a)}))
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Var{i2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Ref{r2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Ann{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Let{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Typ{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Min{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.All{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Lam{l2, y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Ap{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Tup{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Prj{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Enu{ks2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Lab{l2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Mat{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Efq{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Eql{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Rfl{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Tup{q, a, b}, S.Rwt{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Enu{ks}}:
      lab.ok(bk, c, k, ks, S.mem(ks, k), {==})
    case 1n+g Kn.TD{c, S.Lab{k}, S.Var{i2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Ref{r2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Ann{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Let{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Typ{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Min{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.All{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Lam{l2, y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Ap{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Sig{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Tup{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Prj{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Lab{l2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Mat{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Efq{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Eql{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Rfl{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Lab{k}, S.Rwt{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Sig{r, D, B0}, P0}}:
      prj.ok(bk, c, h, q, r, D, B0, P0, S.q.live(q), {==}, Kn.tc(g, bk, Kn.TC{c, h, S.All{S.q.fld(r, q), D, S.All{q, B0, S.sub(P0, S.sb.tup(r))}}}), tc.ok(g, bk, hc, Kn.TC{c, h, S.All{S.q.fld(r, q), D, S.All{q, B0, S.sub(P0, S.sb.tup(r))}}}))
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Var{i2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Ref{r2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Ann{y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Let{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Typ{y2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Min{y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.All{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Lam{l2, y2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Ap{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Tup{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Prj{y2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Enu{ks2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Lab{l2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Mat{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Efq{}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Eql{y2, z2, o2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Rfl{}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.All{q, S.Rwt{y2, z2, o2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Var{i2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Ref{r2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Ann{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Let{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Typ{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Min{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Lam{l2, y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Ap{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Sig{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Tup{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Prj{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Enu{ks2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Lab{l2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Mat{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Efq{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Eql{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Rfl{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Prj{h}, S.Rwt{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Enu{ks}, P0}}:
      mat.ok(bk, c, k, h, m, q, ks, P0, Bool.and(S.q.live(q), S.mem(ks, k)), {==}, Kn.tc(g, bk, Kn.TC{c, h, S.inst(P0, S.Lab{k})}), Kn.tc(g, bk, Kn.TC{c, m, S.All{q, S.Enu{S.del(ks, k)}, P0}}), tc.ok(g, bk, hc, Kn.TC{c, h, S.inst(P0, S.Lab{k})}), tc.ok(g, bk, hc, Kn.TC{c, m, S.All{q, S.Enu{S.del(ks, k)}, P0}}))
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Var{i2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Ref{r2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Ann{y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Let{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Typ{y2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Min{y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.All{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Lam{l2, y2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Ap{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Sig{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Tup{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Prj{y2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Lab{l2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Mat{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Efq{}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Eql{y2, z2, o2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Rfl{}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.All{q, S.Rwt{y2, z2, o2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Var{i2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Ref{r2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Ann{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Let{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Typ{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Min{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Lam{l2, y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Ap{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Sig{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Tup{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Prj{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Enu{ks2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Lab{l2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Mat{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Efq{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Eql{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Rfl{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Mat{k, h, m}, S.Rwt{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Enu{Nil{}}, P0}}:
      efq.ok(bk, c, q, P0, S.q.live(q), {==})
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Enu{Con{k0, ks}}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Var{i2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Ref{r2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Ann{y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Let{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Typ{y2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Min{y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.All{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Lam{l2, y2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Ap{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Sig{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Tup{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Prj{y2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Lab{l2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Mat{l2, y2, z2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Efq{}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Eql{y2, z2, o2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Rfl{}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.All{q, S.Rwt{y2, z2, o2}, P0}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Var{i2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Ref{r2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Ann{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Let{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Typ{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Min{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Lam{l2, y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Ap{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Sig{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Tup{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Prj{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Enu{ks2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Lab{l2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Mat{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Efq{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Eql{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Rfl{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Efq{}, S.Rwt{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Eql{a, b, A}}:
      rfl.ok(g, bk, hc, c, a, b, A, Kn.cv(g, bk, Kn.CV{a, b}), {==})
    case 1n+g Kn.TD{c, S.Rfl{}, S.Var{i2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Ref{r2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Ann{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Let{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Typ{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Min{y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.All{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Lam{l2, y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Ap{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Sig{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Tup{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Prj{y2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Enu{ks2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Lab{l2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Mat{l2, y2, z2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Efq{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Rfl{}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rfl{}, S.Rwt{y2, z2, o2}}:
      Unit{}
    case 1n+g Kn.TD{c, S.Var{i}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.Ref{r}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.Ann{y, z}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.Let{l, y, z}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.Typ{y}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.Min{y, z}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.All{l, y, z}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.Ap{l, y, z}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.Enu{ks}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.Eql{y, z, o}, A}:
      Unit{}
    case 1n+g Kn.TD{c, S.Rwt{y, z, o}, A}:
      Unit{}
    case 1n+g Kn.TLi{c, q, v, b, Kn.KY{V}}:
      h1 => leti.ok(bk, c, q, v, b, V, Kn.tc(g, bk, Kn.TC{c, Kn.on2(q, V), S.T2()}), Kn.tc(g, bk, Kn.TI{V <> c, b}), h1, tc.ok(g, bk, hc, Kn.TC{c, Kn.on2(q, V), S.T2()}), tc.ok(g, bk, hc, Kn.TI{V <> c, b}))
    case 1n+g Kn.TLi{c, q, v, b, Kn.KN{}}:
      h1 => Unit{}
    case 1n+g Kn.TLe{c, q, v, b, A, Kn.KY{V}}:
      h1 => tc.ok(g, bk, hc, Kn.TLe2{c, q, v, b, A, V, Kn.tc(g, bk, Kn.TC{c, Kn.on2(q, V), S.T2()}), Kn.tc(g, bk, Kn.TC{V <> c, b, S.shift(A, 0n, 1n)})})(h1, tc.ok(g, bk, hc, Kn.TC{c, Kn.on2(q, V), S.T2()}), tc.ok(g, bk, hc, Kn.TC{V <> c, b, S.shift(A, 0n, 1n)}))
    case 1n+g Kn.TLe{c, q, v, b, A, Kn.KN{}}:
      h1 => Unit{}
    case 1n+g Kn.TLe2{c, q, v, b, A, V, Kn.KY{k}, Kn.KY{o}}:
      h1 => hk => hb => leta.ok(bk, c, q, v, b, A, V, h1, hk, hb)
    case 1n+g Kn.TLe2{c, q, v, b, A, V, Kn.KY{k}, Kn.KN{}}:
      h1 => hk => hb => letb.ok(bk, c, q, v, b, A, V, Kn.tc(g, bk, Kn.TC{c, S.inst(b, v), A}), h1, hk, tc.ok(g, bk, hc, Kn.TC{c, S.inst(b, v), A}))
    case 1n+g Kn.TLe2{c, q, v, b, A, V, Kn.KN{}, rb}:
      h1 => hk => hb => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Eql{x, y, X0}}}:
      h1 => rwt.ok(g, bk, hc, c, e, P0, b, A, x, y, X0, Kn.cv(g, bk, Kn.FT{S.inst(S.inst(P0, S.shift(e, 0n, 1n)), y), A}), {==}, Kn.tc(g, bk, Kn.TC{S.Eql{S.shift(x, 0n, 1n), S.Var{0n}, S.shift(X0, 0n, 1n)} <> X0 <> c, P0, S.T1()}), Kn.tc(g, bk, Kn.TC{c, b, S.inst(S.inst(P0, S.Rfl{}), x)}), h1, tc.ok(g, bk, hc, Kn.TC{S.Eql{S.shift(x, 0n, 1n), S.Var{0n}, S.shift(X0, 0n, 1n)} <> X0 <> c, P0, S.T1()}), tc.ok(g, bk, hc, Kn.TC{c, b, S.inst(S.inst(P0, S.Rfl{}), x)}))
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Var{i}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Ref{r}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Ann{y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Let{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Typ{y}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Min{y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.All{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Lam{l, y}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Ap{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Sig{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Tup{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Prj{y}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Enu{ks}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Lab{l}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Mat{l, y, z}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Efq{}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Rfl{}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KY{S.Rwt{y, z, o}}}:
      h1 => Unit{}
    case 1n+g Kn.TRw{c, e, P0, b, A, Kn.KN{}}:
      h1 => Unit{}
    case 1n+g Kn.TEl{True{}, c, q, a, i, A, Some{D}}:
      ed => el.ok(bk, c, q, a, i, A, D, ed, Kn.teq(S.inst(S.sub(A, Kn.pick(i)), S.Var{i}), A), {==}, Kn.tc(g, bk, Kn.TC{c, a, S.All{q, S.shift(D, 0n, 1n+i), S.sub(A, Kn.pick(i))}}), tc.ok(g, bk, hc, Kn.TC{c, a, S.All{q, S.shift(D, 0n, 1n+i), S.sub(A, Kn.pick(i))}}))
    case 1n+g Kn.TEl{True{}, c, q, a, i, A, None{}}:
      ed => Unit{}
    case 1n+g Kn.TEl{False{}, c, q, a, i, A, d}:
      ed => fb.ok(g, bk, hc, c, S.Ap{q, a, S.Var{i}}, A, Kn.tc(g, bk, Kn.TI{c, S.Ap{q, a, S.Var{i}}}), tc.ok(g, bk, hc, Kn.TI{c, S.Ap{q, a, S.Var{i}}}))
    case 1n+g Kn.TEn{True{}, c, q, a, x, A}:
      tc.ok(g, bk, hc, Kn.TEn2{c, q, a, x, A, Kn.tc(g, bk, Kn.TI{c, x})})(tc.ok(g, bk, hc, Kn.TI{c, x}))
    case 1n+g Kn.TEn{False{}, c, q, a, x, A}:
      fb.ok(g, bk, hc, c, S.Ap{q, a, x}, A, Kn.tc(g, bk, Kn.TI{c, S.Ap{q, a, x}}), tc.ok(g, bk, hc, Kn.TI{c, S.Ap{q, a, x}}))
    case 1n+g Kn.TEn2{c, q, a, x, A, Kn.KY{X0}}:
      h1 => en.ok(bk, c, q, a, x, A, X0, Kn.tc(g, bk, Kn.TC{c, a, S.All{q, X0, S.shift(A, 0n, 1n)}}), h1, tc.ok(g, bk, hc, Kn.TC{c, a, S.All{q, X0, S.shift(A, 0n, 1n)}}))
    case 1n+g Kn.TEn2{c, q, a, x, A, Kn.KN{}}:
      h1 => Unit{}

# The book
# --------

# a check that answered yes
def chk.yes(-bk: S.Book, -c: List<&2, S.Tm>, -t: S.Tm, -A: S.Tm, r: Kn.KR, e: {Kn.ok(r) == True{} : Bool}, h: Chk(bk, c, t, A, r)) -> S.Typed<bk, c, t, A>:
  match r:
    case Kn.KY{o}:
      h
    case Kn.KN{}:
      E.no(S.Typed<bk, c, t, A>, e)

# A def the kernel accepts is typed, in any book whose bodies are closed
# (the other defs may be anything: the machine's operations, which no
# rule types, among them): its type is a type,
def def.ty(+bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +A: S.Tm, +v: S.Tm, e: {Kn.def.ok(bk, S.Def{A, v}) == True{} : Bool}) -> S.Typed<bk, [], A, S.T1()>:
  chk.yes(bk, [], A, S.T1(), Kn.tc(Kn.fuel(), bk, Kn.TC{[], A, S.T1()}),
    G.and.l(Kn.ok(Kn.tc(Kn.fuel(), bk, Kn.TC{[], A, S.T1()})), Kn.ok(Kn.tc(Kn.fuel(), bk, Kn.TC{[], v, A})), e),
    tc.ok(Kn.fuel(), bk, hc, Kn.TC{[], A, S.T1()}))

# and its body has it.
def def.tm(+bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +A: S.Tm, +v: S.Tm, e: {Kn.def.ok(bk, S.Def{A, v}) == True{} : Bool}) -> S.Typed<bk, [], v, A>:
  chk.yes(bk, [], v, A, Kn.tc(Kn.fuel(), bk, Kn.TC{[], v, A}),
    G.and.r(Kn.ok(Kn.tc(Kn.fuel(), bk, Kn.TC{[], A, S.T1()})), Kn.ok(Kn.tc(Kn.fuel(), bk, Kn.TC{[], v, A})), e),
    tc.ok(Kn.fuel(), bk, hc, Kn.TC{[], v, A}))

# So the defs the kernel accepts, each with a closed body, are well typed.
def defs.ok(+bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, ds: List<&2, S.Def>, +e: {Kn.defs.ok(bk, ds) == True{} : Bool}, +ec: {Kn.closed(ds) == True{} : Bool}) -> S.Defs<bk, ds>:
  match ds:
    case Nil{}:
      S.Defs.nil{{==}}
    case Con{S.Def{+A, +v}, +r}:
      S.Defs.con{A, v, r,
        def.ty(bk, hc, A, v, G.and.l(Kn.def.ok(bk, S.Def{A, v}), Kn.defs.ok(bk, r), e)),
        def.tm(bk, hc, A, v, G.and.l(Kn.def.ok(bk, S.Def{A, v}), Kn.defs.ok(bk, r), e)),
        E.teq.ok(S.shift(v, 0n, 1n), v, G.and.l(Kn.teq(S.shift(v, 0n, 1n), v), Kn.closed(r), ec)),
        defs.ok(bk, hc, r, G.and.r(Kn.def.ok(bk, S.Def{A, v}), Kn.defs.ok(bk, r), e), G.and.r(Kn.teq(S.shift(v, 0n, 1n), v), Kn.closed(r), ec)),
        {==}}

# A book the kernel accepts is well typed.
def kernel(+bk: S.Book, +e: {Kn.book(bk) == True{} : Bool}) -> S.WellTyped(bk):
  defs.ok(bk, G.and.l(Kn.closed(bk), Kn.defs.ok(bk, bk), e), bk, G.and.r(Kn.closed(bk), Kn.defs.ok(bk, bk), e), G.and.l(Kn.closed(bk), Kn.defs.ok(bk, bk), e))

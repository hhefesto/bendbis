import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Sub.bend as U
import ./Closed.bend as Cl
import ./Uses.bend as Us
import ./Keep.bend as K
import ./Ers.bend as E

# The law erased: a def answers the same, in the same steps, with the
# dead parts of its book forgotten (S.erase: all but a dead argument that
# is a variable). Of any book whose bodies are closed
# and affine (K.gbk), which a book the checker accepts is.
#
# A term and its erasure go on together: where one is a value the other is
# (vl), and their steps agree once their dead parts are forgotten (st). In
# the walk of a case tree (wsim) the erasure's values and arguments are
# the term's, each with a flag: with it, the value's erasure; without it,
# nothing, where the variable does not run or the argument is dead. A
# step is from a term's erasure, and its next term is the erasure of no
# term: so the run in the erased book is taken up from the erasure of
# that term (run), which is the law again, of the erased book.

# Arguments with flags
# --------------------

# every dead field a match on this pair could hand on is no variable
def pt(x: S.Tm) -> Bool:
  match x:
    case S.Tup{r, +a, b}:
      Bool.and(Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), pt(b))
    case u:
      True{}

def pick.i(c: Bool, -a: Bool, -b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.pick(Bool, c, a, b) == True{} : Bool}:
  match c:
    case True{}:
      ea
    case False{}:
      eb

def cl.pt(+x: S.Tm, +e: {Cl.cl(x, 0n) == True{} : Bool}) -> {pt(x) == True{} : Bool}:
  match x:
    case S.Tup{+r, +a, +b}:
      Us.and.i(Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), pt(b),
        pick.i(S.q.live(r), pt(a), E.nv(a), cl.pt(a, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), e)), E.cl.nv(a, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), e))),
        cl.pt(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), e)))
    case S.Var{+i}:
      {==}
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

def pk.cl(l: Bool, +x: S.Tm, +cx: {Cl.cl(x, 0n) == True{} : Bool}) -> {Bool.pick(Bool, l, pt(x), E.nv(x)) == True{} : Bool}:
  match l:
    case True{}:
      cl.pt(x, cx)
    case False{}:
      E.cl.nv(x, cx)

def lnl(l: Bool) -> {Bool.or(l, Bool.not(l)) == True{} : Bool}:
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

# An argument and its flag.
type FA is Data:
  FA{+fl: Bool, +q: S.Q, +x: S.Tm}

# the arguments; what stands for them in the erasure
def a1(fx: List<&2, FA>) -> List<&2, S.Arg>:
  match fx:
    case Nil{}:
      []
    case Con{FA{fl, q, x}, r}:
      S.Arg{q, x} <> a1(r)

def a2(fx: List<&2, FA>) -> List<&2, S.Arg>:
  match fx:
    case Nil{}:
      []
    case Con{FA{fl, q, x}, r}:
      S.Arg{q, S.erase.if(fl, S.erase(x))} <> a2(r)

# an argument with no flag is dead and no variable; one with a flag may
# be split
def okf(fx: List<&2, FA>) -> Bool:
  match fx:
    case Nil{}:
      True{}
    case Con{FA{+fl, q, +x}, r}:
      Bool.and(Bool.and(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x))), okf(r))

# the same of values
def oke(fe: List<&2, E.FE>) -> Bool:
  match fe:
    case Nil{}:
      True{}
    case Con{E.FE{+fl, +x}, r}:
      Bool.and(Bool.pick(Bool, fl, pt(x), E.nv(x)), oke(r))

def pk.nv(fl: Bool, -x: S.Tm, e: {Bool.pick(Bool, fl, pt(x), E.nv(x)) == True{} : Bool}) -> {Bool.or(fl, E.nv(x)) == True{} : Bool}:
  match fl:
    case True{}:
      {==}
    case False{}:
      e

def oke.nvs(fe: List<&2, E.FE>, +e: {oke(fe) == True{} : Bool}) -> {E.nvs(fe) == True{} : Bool}:
  match fe:
    case Nil{}:
      {==}
    case Con{E.FE{+fl, +x}, +r}:
      Us.and.i(Bool.or(fl, E.nv(x)), E.nvs(r), pk.nv(fl, x, G.and.l(Bool.pick(Bool, fl, pt(x), E.nv(x)), oke(r), e)), oke.nvs(r, G.and.r(Bool.pick(Bool, fl, pt(x), E.nv(x)), oke(r), e)))

# A walk's result, its leaf's dead parts forgotten.
def ew(w: S.W) -> S.W:
  match w:
    case S.Need{}:
      S.Need{}
    case S.Leaf{t}:
      S.Leaf{S.erase(t)}
    case S.Stuck{}:
      S.Stuck{}

def ew.if(c: Bool, -w2: S.W, -w1: S.W, k: {c == True{} : Bool} -> {ew(w2) == ew(w1) : S.W}) -> {ew(S.w.if(c, w2)) == ew(S.w.if(c, w1)) : S.W}:
  match c:
    case True{}:
      k({==})
    case False{}:
      {==}

def ew.pick(c: Bool, -a2: S.W, -b2: S.W, -a1: S.W, -b1: S.W, ea: {ew(a2) == ew(a1) : S.W}, eb: {ew(b2) == ew(b1) : S.W}) -> {ew(S.w.pick(c, a2, b2)) == ew(S.w.pick(c, a1, b1)) : S.W}:
  match c:
    case True{}:
      ea
    case False{}:
      eb

def lf(-a: S.Tm, -b: S.Tm, e: {a == b : S.Tm}) -> {S.Leaf{a} == S.Leaf{b} : S.W}:
  %e : {S.Leaf{a} == S.Leaf{_} : S.W}
  {==}

def c.arg(-l: Bool, -a: S.Tm, -b: S.Tm, -c: S.Tm, -d: S.Tm, e: {a == b : S.Tm}, f: {c == d : S.Tm}) -> {S.erase.arg(l, a, c) == S.erase.arg(l, b, d) : S.Tm}:
  %e : {S.erase.arg(l, a, c) == S.erase.arg(l, _, d) : S.Tm}
  %f : {S.erase.arg(l, a, c) == S.erase.arg(l, a, _) : S.Tm}
  {==}

# An argument and what stands for it are one argument, erased.
def arg.e(fl: Bool, q: S.Q, +x: S.Tm, ho: {Bool.or(fl, Bool.not(S.q.live(q))) == True{} : Bool}, hp: {Bool.pick(Bool, fl, pt(x), E.nv(x)) == True{} : Bool}) -> {S.erase.arg(S.q.live(q), S.erase(S.erase.if(fl, S.erase(x))), S.erase.dead(S.erase.if(fl, S.erase(x)))) == S.erase.arg(S.q.live(q), S.erase(x), S.erase.dead(x)) : S.Tm}:
  match fl q:
    case True{} S.Q0{}:
      c.arg(S.q.live(S.Q0{}), S.erase(S.erase(x)), S.erase(x), S.erase.dead(S.erase(x)), S.erase.dead(x), E.idem(x), E.d.e(x))
    case True{} S.Q1{}:
      c.arg(S.q.live(S.Q1{}), S.erase(S.erase(x)), S.erase(x), S.erase.dead(S.erase(x)), S.erase.dead(x), E.idem(x), E.d.e(x))
    case True{} S.Q2{}:
      c.arg(S.q.live(S.Q2{}), S.erase(S.erase(x)), S.erase(x), S.erase.dead(S.erase(x)), S.erase.dead(x), E.idem(x), E.d.e(x))
    case False{} S.Q0{}:
      Equal.sym(S.Tm, S.erase.dead(x), S.Rfl{}, E.d.rfl(x, hp))
    case False{} S.Q1{}:
      Us.no({S.erase(S.Rfl{}) == S.erase(x) : S.Tm}, ho)
    case False{} S.Q2{}:
      Us.no({S.erase(S.Rfl{}) == S.erase(x) : S.Tm}, ho)

# A term on its arguments, and what stands for both.
def sp.e(fx: List<&2, FA>, +t2: S.Tm, +t1: S.Tm, +et: {S.erase(t2) == S.erase(t1) : S.Tm}, +hf: {okf(fx) == True{} : Bool}) -> {S.erase(S.spine(a2(fx), t2)) == S.erase(S.spine(a1(fx), t1)) : S.Tm}:
  match fx:
    case Nil{}:
      et
    case Con{FA{+fl, +q, +x}, +r}:
      sp.e(r, S.Ap{q, t2, S.erase.if(fl, S.erase(x))}, S.Ap{q, t1, x},
        T.e2(u => w => S.Ap{q, u, w}, S.erase(t2), S.erase(t1), S.erase.arg(S.q.live(q), S.erase(S.erase.if(fl, S.erase(x))), S.erase.dead(S.erase.if(fl, S.erase(x)))), S.erase.arg(S.q.live(q), S.erase(x), S.erase.dead(x)), et,
          arg.e(fl, q, x, G.and.l(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x)), G.and.l(Bool.and(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x))), okf(r), hf)), G.and.r(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x)), G.and.l(Bool.and(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x))), okf(r), hf)))),
        G.and.r(Bool.and(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x))), okf(r), hf))

# A leaf: the tree's term under the values, on the arguments left.
def leaf.e(+u: S.Tm, +fe: List<&2, E.FE>, +fx: List<&2, FA>, +hq: {Us.quiet(E.fls(fe), True{}, u, 0n) == True{} : Bool}, +he: {oke(fe) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {S.erase(S.spine(a2(fx), S.sub(S.erase(u), S.Sb{E.e2(fe), 0n}))) == S.erase(S.spine(a1(fx), S.sub(u, S.Sb{E.e1(fe), 0n}))) : S.Tm}:
  sp.e(fx, S.sub(S.erase(u), S.Sb{E.e2(fe), 0n}), S.sub(u, S.Sb{E.e1(fe), 0n}), E.subl(u, fe, 0n, hq, oke.nvs(fe, he)), hf)

# The walk of a case tree
# -----------------------

# a value handed on as an argument: what stands for it, by its flag
def at2(fe: List<&2, E.FE>, v: Nat) -> {S.erase.if(Us.wat(E.fls(fe), v), S.erase(S.sb.at(E.e1(fe), v, 0n))) == S.sb.at(E.e2(fe), v, 0n) : S.Tm}:
  match fe v:
    case Nil{} a:
      {==}
    case Con{E.FE{fl, x}, r} 0n:
      {==}
    case Con{E.FE{fl, x}, +r} 1n+a:
      at2(r, a)

def pk.at(fe: List<&2, E.FE>, v: Nat, +he: {oke(fe) == True{} : Bool}) -> {Bool.pick(Bool, Us.wat(E.fls(fe), v), pt(S.sb.at(E.e1(fe), v, 0n)), E.nv(S.sb.at(E.e1(fe), v, 0n))) == True{} : Bool}:
  match fe v:
    case Nil{} a:
      {==}
    case Con{E.FE{+fl, +x}, +r} 0n:
      G.and.l(Bool.pick(Bool, fl, pt(x), E.nv(x)), oke(r), he)
    case Con{E.FE{+fl, +x}, +r} 1n+a:
      pk.at(r, a, G.and.r(Bool.pick(Bool, fl, pt(x), E.nv(x)), oke(r), he))

# with a flag if the argument is live
def arg.fl(q: S.Q, +v: Nat, +ws: List<&2, Bool>, +e: {Us.quiet(ws, S.q.live(q), S.Var{v}, 0n) == True{} : Bool}) -> {Bool.or(Us.wat(ws, v), Bool.not(S.q.live(q))) == True{} : Bool}:
  match q:
    case S.Q0{}:
      Us.or.r(Us.wat(ws, v), True{}, {==})
    case S.Q1{}:
      Us.or.l(Us.wat(ws, v), False{}, Us.q.var(v, ws, e))
    case S.Q2{}:
      Us.or.l(Us.wat(ws, v), False{}, Us.q.var(v, ws, e))

def c.cnd(-s: Bool, -n: Bool, -a: Bool, -b: Bool, e: {a == b : Bool}) -> {Bool.and(s, Bool.or(n, a)) == Bool.and(s, Bool.or(n, b)) : Bool}:
  %e : {Bool.and(s, Bool.or(n, a)) == Bool.and(s, Bool.or(n, _)) : Bool}
  {==}

# A lambda takes an argument and what stands for it alike.
def lam.c(fl: Bool, p: S.Q, q: S.Q, +x: S.Tm, ho: {Bool.or(fl, Bool.not(S.q.live(q))) == True{} : Bool}) -> {Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))) == Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(S.erase.if(fl, S.erase(x))))) : Bool}:
  match fl p q:
    case True{} S.Q0{} S.Q0{}:
      c.cnd(S.same(S.q.live(S.Q0{}), S.q.live(S.Q0{})), Bool.not(S.q.eq(S.Q0{}, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
    case True{} S.Q0{} S.Q1{}:
      c.cnd(S.same(S.q.live(S.Q0{}), S.q.live(S.Q1{})), Bool.not(S.q.eq(S.Q0{}, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
    case True{} S.Q0{} S.Q2{}:
      c.cnd(S.same(S.q.live(S.Q0{}), S.q.live(S.Q2{})), Bool.not(S.q.eq(S.Q0{}, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
    case True{} S.Q1{} S.Q0{}:
      c.cnd(S.same(S.q.live(S.Q1{}), S.q.live(S.Q0{})), Bool.not(S.q.eq(S.Q1{}, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
    case True{} S.Q1{} S.Q1{}:
      c.cnd(S.same(S.q.live(S.Q1{}), S.q.live(S.Q1{})), Bool.not(S.q.eq(S.Q1{}, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
    case True{} S.Q1{} S.Q2{}:
      c.cnd(S.same(S.q.live(S.Q1{}), S.q.live(S.Q2{})), Bool.not(S.q.eq(S.Q1{}, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
    case True{} S.Q2{} S.Q0{}:
      c.cnd(S.same(S.q.live(S.Q2{}), S.q.live(S.Q0{})), Bool.not(S.q.eq(S.Q2{}, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
    case True{} S.Q2{} S.Q1{}:
      c.cnd(S.same(S.q.live(S.Q2{}), S.q.live(S.Q1{})), Bool.not(S.q.eq(S.Q2{}, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
    case True{} S.Q2{} S.Q2{}:
      c.cnd(S.same(S.q.live(S.Q2{}), S.q.live(S.Q2{})), Bool.not(S.q.eq(S.Q2{}, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
    case False{} S.Q0{} S.Q0{}:
      {==}
    case False{} S.Q0{} S.Q1{}:
      {==}
    case False{} S.Q0{} S.Q2{}:
      {==}
    case False{} S.Q1{} S.Q0{}:
      {==}
    case False{} S.Q1{} S.Q1{}:
      {==}
    case False{} S.Q1{} S.Q2{}:
      {==}
    case False{} S.Q2{} S.Q0{}:
      {==}
    case False{} S.Q2{} S.Q1{}:
      Us.no({S.data(x) == True{} : Bool}, ho)
    case False{} S.Q2{} S.Q2{}:
      Us.no({S.data(x) == True{} : Bool}, ho)

# and its variable has its flag, or does not run
def lam.q(fl: Bool, p: S.Q, q: S.Q, -n: Nat, es: {S.same(S.q.live(p), S.q.live(q)) == True{} : Bool}, al: {S.q.allows(p, n) == True{} : Bool}, ho: {Bool.or(fl, Bool.not(S.q.live(q))) == True{} : Bool}) -> {Bool.or(fl, Nat.is_eq(n, 0n)) == True{} : Bool}:
  match fl p q:
    case True{} S.Q0{} S.Q0{}:
      {==}
    case True{} S.Q0{} S.Q1{}:
      {==}
    case True{} S.Q0{} S.Q2{}:
      {==}
    case True{} S.Q1{} S.Q0{}:
      {==}
    case True{} S.Q1{} S.Q1{}:
      {==}
    case True{} S.Q1{} S.Q2{}:
      {==}
    case True{} S.Q2{} S.Q0{}:
      {==}
    case True{} S.Q2{} S.Q1{}:
      {==}
    case True{} S.Q2{} S.Q2{}:
      {==}
    case False{} S.Q0{} S.Q0{}:
      al
    case False{} S.Q0{} S.Q1{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)
    case False{} S.Q0{} S.Q2{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)
    case False{} S.Q1{} S.Q0{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, es)
    case False{} S.Q1{} S.Q1{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)
    case False{} S.Q1{} S.Q2{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)
    case False{} S.Q2{} S.Q0{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, es)
    case False{} S.Q2{} S.Q1{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)
    case False{} S.Q2{} S.Q2{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)

# a match on a dead argument is stuck, whatever the argument
def prj.dead.t(q: S.Q, -h: S.Tm, -e: List<&2, S.Tm>, -r: S.Q, -a: S.Tm, -b: S.Tm, -s: List<&2, S.Arg>, dq: {Bool.not(S.q.live(q)) == True{} : Bool}) -> {S.Stuck{} == S.walk(S.Prj{h}, e, S.Arg{q, S.Tup{r, a, b}} <> s) : S.W}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      Us.no({S.Stuck{} == S.walk(h, e, S.Arg{S.q.fld(r, S.Q1{}), a} <> S.Arg{S.Q1{}, b} <> s) : S.W}, dq)
    case S.Q2{}:
      Us.no({S.Stuck{} == S.walk(h, e, S.Arg{S.q.fld(r, S.Q2{}), a} <> S.Arg{S.Q2{}, b} <> s) : S.W}, dq)

def prj.dead(-h: S.Tm, -e: List<&2, S.Tm>, +q: S.Q, x: S.Tm, -s: List<&2, S.Arg>, dq: {Bool.not(S.q.live(q)) == True{} : Bool}) -> {S.Stuck{} == S.walk(S.Prj{h}, e, S.Arg{q, x} <> s) : S.W}:
  match x:
    case S.Tup{+l, +y, +z}:
      prj.dead.t(q, h, e, l, y, z, s, dq)
    case S.Var{+i}:
      {==}
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

def mat.dead.l(q: S.Q, -k: Nat, -h: S.Tm, -mm: S.Tm, -e: List<&2, S.Tm>, -j: Nat, -s: List<&2, S.Arg>, dq: {Bool.not(S.q.live(q)) == True{} : Bool}) -> {S.Stuck{} == S.walk(S.Mat{k, h, mm}, e, S.Arg{q, S.Lab{j}} <> s) : S.W}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      Us.no({S.Stuck{} == S.w.pick(Nat.is_eq(j, k), S.walk(h, e, s), S.walk(mm, e, S.Arg{S.Q1{}, S.Lab{j}} <> s)) : S.W}, dq)
    case S.Q2{}:
      Us.no({S.Stuck{} == S.w.pick(Nat.is_eq(j, k), S.walk(h, e, s), S.walk(mm, e, S.Arg{S.Q2{}, S.Lab{j}} <> s)) : S.W}, dq)

def mat.dead(-k: Nat, -h: S.Tm, -mm: S.Tm, -e: List<&2, S.Tm>, +q: S.Q, x: S.Tm, -s: List<&2, S.Arg>, dq: {Bool.not(S.q.live(q)) == True{} : Bool}) -> {S.Stuck{} == S.walk(S.Mat{k, h, mm}, e, S.Arg{q, x} <> s) : S.W}:
  match x:
    case S.Lab{+l}:
      mat.dead.l(q, k, h, mm, e, l, s, dq)
    case S.Var{+i}:
      {==}
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

# a call on an argument that is no variable is a leaf
def walk.nv(-q: S.Q, -g: S.Tm, -e: List<&2, S.Tm>, -s: List<&2, S.Arg>, x: S.Tm, nx: {E.nv(x) == True{} : Bool}) -> {S.Leaf{S.spine(s, S.sub(S.Ap{q, g, x}, S.Sb{e, 0n}))} == S.walk(S.Ap{q, g, x}, e, s) : S.W}:
  match x:
    case S.Var{+i}:
      Us.no({S.Leaf{S.spine(s, S.sub(S.Ap{q, g, S.Var{i}}, S.Sb{e, 0n}))} == S.walk(S.Ap{q, g, S.Var{i}}, e, s) : S.W}, nx)
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

def nv.arg(l: Bool, -a: S.Tm, -d: S.Tm, na: {E.nv(a) == True{} : Bool}, nd: {E.nv(d) == True{} : Bool}) -> {E.nv(S.erase.arg(l, a, d)) == True{} : Bool}:
  match l:
    case True{}:
      na
    case False{}:
      nd

# an argument that is a variable stays, live or dead
def ea.var(q: S.Q, -v: Nat) -> {S.Var{v} == S.erase.arg(S.q.live(q), S.Var{v}, S.Var{v}) : S.Tm}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

def ea.varr(q: S.Q, -v: Nat) -> {S.erase.arg(S.q.live(q), S.Var{v}, S.Var{v}) == S.Var{v} : S.Tm}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

def fld.o(r: S.Q, -q: S.Q) -> {Bool.or(S.q.live(r), Bool.not(S.q.live(S.q.fld(r, q)))) == True{} : Bool}:
  match r:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

# The walk of an affine tree's erasure, on what stands for the values and
# the arguments, goes as the tree's walk does, and leaves it at the same
# term, once the dead parts are forgotten.
def wsim(+t: S.Tm, +fe: List<&2, E.FE>, +fx: List<&2, FA>, +ha: {S.affine(t) == True{} : Bool}, +hq: {Us.quiet(E.fls(fe), True{}, t, 0n) == True{} : Bool}, +he: {oke(fe) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {ew(S.walk(S.erase(t), E.e2(fe), a2(fx))) == ew(S.walk(t, E.e1(fe), a1(fx))) : S.W}:
  match t fx:
    case S.Lam{+p, +f} Nil{}:
      {==}
    case S.Lam{+p, +f} Con{FA{+fl, +q, +x}, +r}:
      %lam.c(fl, p, q, x, G.and.l(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x)), G.and.l(Bool.and(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x))), okf(r), hf))) : {ew(S.w.if(_, S.walk(S.erase(f), S.erase.if(fl, S.erase(x)) <> E.e2(fe), a2(r)))) == ew(S.w.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))), S.walk(f, x <> E.e1(fe), a1(r)))) : S.W}
      ew.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))), S.walk(S.erase(f), S.erase.if(fl, S.erase(x)) <> E.e2(fe), a2(r)), S.walk(f, x <> E.e1(fe), a1(r)),
        ec => wsim(f, E.FE{fl, x} <> fe, r, G.and.r(S.q.allows(p, S.uses(f, 0n)), S.affine(f), ha),
          Us.and.i(Bool.or(fl, Nat.is_eq(Us.cu(True{}, f, 0n), 0n)), Us.quiet(E.fls(fe), True{}, f, 1n),
            lam.q(fl, p, q, S.uses(f, 0n), G.and.l(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x)), ec), G.and.l(S.q.allows(p, S.uses(f, 0n)), S.affine(f), ha), G.and.l(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x)), G.and.l(Bool.and(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x))), okf(r), hf))),
            Us.q.lam(E.fls(fe), p, f, 0n, hq)),
          Us.and.i(Bool.pick(Bool, fl, pt(x), E.nv(x)), oke(fe), G.and.r(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x)), G.and.l(Bool.and(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x))), okf(r), hf)), he),
          G.and.r(Bool.and(Bool.or(fl, Bool.not(S.q.live(q))), Bool.pick(Bool, fl, pt(x), E.nv(x))), okf(r), hf)))
    case S.Prj{+h} Nil{}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Tup{+r, +a, +b}}, +s}:
      ew.if(S.q.live(q), S.walk(S.erase(h), E.e2(fe), S.Arg{S.q.fld(r, q), S.erase.if(S.q.live(r), S.erase(a))} <> S.Arg{q, S.erase(b)} <> a2(s)), S.walk(h, E.e1(fe), S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> a1(s)),
        lq => wsim(h, fe, FA{S.q.live(r), S.q.fld(r, q), a} <> FA{True{}, q, b} <> s, ha, Us.q.prj(E.fls(fe), h, 0n, hq), he,
          Us.and.i(Bool.and(Bool.or(S.q.live(r), Bool.not(S.q.live(S.q.fld(r, q)))), Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a))), Bool.and(pt(b), okf(s)),
            Us.and.i(Bool.or(S.q.live(r), Bool.not(S.q.live(S.q.fld(r, q)))), Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), fld.o(r, q), G.and.l(Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), pt(b), G.and.l(Bool.and(Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), pt(b)), okf(s), hf))),
            Us.and.i(pt(b), okf(s), G.and.r(Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), pt(b), G.and.l(Bool.and(Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), pt(b)), okf(s), hf)), G.and.r(Bool.and(Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), pt(b)), okf(s), hf)))))
    case S.Prj{+h} Con{FA{True{}, +q, S.Var{+i}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Ref{+r}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Ann{+y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Let{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Typ{+y}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Min{+y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.All{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Lam{+l, +y}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Ap{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Sig{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Prj{+y}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Enu{+ks}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Lab{+l}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Mat{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Efq{}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Eql{+y, +z, +o}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Rfl{}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Rwt{+y, +z, +o}}, +s}:
      {==}
    case S.Prj{+h} Con{FA{False{}, +q, +x}, +s}:
      %prj.dead(h, E.e1(fe), q, x, a1(s), G.and.l(Bool.not(S.q.live(q)), E.nv(x), G.and.l(Bool.and(Bool.not(S.q.live(q)), E.nv(x)), okf(s), hf))) : {ew(S.Stuck{}) == ew(_) : S.W}
      {==}
    case S.Mat{+k, +h, +mm} Nil{}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Lab{+j}}, +s}:
      ew.if(S.q.live(q), S.w.pick(Nat.is_eq(j, k), S.walk(S.erase(h), E.e2(fe), a2(s)), S.walk(S.erase(mm), E.e2(fe), S.Arg{q, S.Lab{j}} <> a2(s))), S.w.pick(Nat.is_eq(j, k), S.walk(h, E.e1(fe), a1(s)), S.walk(mm, E.e1(fe), S.Arg{q, S.Lab{j}} <> a1(s))),
        lq => ew.pick(Nat.is_eq(j, k), S.walk(S.erase(h), E.e2(fe), a2(s)), S.walk(S.erase(mm), E.e2(fe), S.Arg{q, S.Lab{j}} <> a2(s)), S.walk(h, E.e1(fe), a1(s)), S.walk(mm, E.e1(fe), S.Arg{q, S.Lab{j}} <> a1(s)),
          wsim(h, fe, s, G.and.l(S.affine(h), S.affine(mm), ha), Us.q.mat.l(E.fls(fe), k, h, mm, 0n, hq), he, G.and.r(Bool.and(Bool.or(True{}, Bool.not(S.q.live(q))), Bool.pick(Bool, True{}, pt(S.Lab{j}), E.nv(S.Lab{j}))), okf(s), hf)),
          wsim(mm, fe, FA{True{}, q, S.Lab{j}} <> s, G.and.r(S.affine(h), S.affine(mm), ha), Us.q.mat.r(E.fls(fe), k, h, mm, 0n, hq), he, hf)))
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Var{+i}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Ref{+r}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Ann{+y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Let{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Typ{+y}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Min{+y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.All{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Lam{+l, +y}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Ap{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Sig{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Tup{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Prj{+y}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Enu{+ks}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Mat{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Efq{}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Eql{+y, +z, +o}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Rfl{}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Rwt{+y, +z, +o}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{False{}, +q, +x}, +s}:
      %mat.dead(k, h, mm, E.e1(fe), q, x, a1(s), G.and.l(Bool.not(S.q.live(q)), E.nv(x), G.and.l(Bool.and(Bool.not(S.q.live(q)), E.nv(x)), okf(s), hf))) : {ew(S.Stuck{}) == ew(_) : S.W}
      {==}
    case S.Efq{} Nil{}:
      {==}
    case S.Efq{} Con{FA{fl, q, x}, s}:
      {==}
    case S.Ap{+q, +f, S.Var{+v}} +s:
      %ea.var(q, v) : {ew(S.walk(S.Ap{q, S.erase(f), _}, E.e2(fe), a2(s))) == ew(S.walk(S.Ap{q, f, S.Var{v}}, E.e1(fe), a1(s))) : S.W}
      %E.th(f) : {ew(S.w.pick(_, S.walk(S.erase(f), E.e2(fe), S.Arg{q, S.sb.at(E.e2(fe), v, 0n)} <> a2(s)), S.Leaf{S.spine(a2(s), S.sub(S.Ap{q, S.erase(f), S.Var{v}}, S.Sb{E.e2(fe), 0n}))})) == ew(S.walk(S.Ap{q, f, S.Var{v}}, E.e1(fe), a1(s))) : S.W}
      %at2(fe, v) : {ew(S.w.pick(S.takes(S.head(f)), S.walk(S.erase(f), E.e2(fe), S.Arg{q, _} <> a2(s)), S.Leaf{S.spine(a2(s), S.sub(S.Ap{q, S.erase(f), S.Var{v}}, S.Sb{E.e2(fe), 0n}))})) == ew(S.walk(S.Ap{q, f, S.Var{v}}, E.e1(fe), a1(s))) : S.W}
      ew.pick(S.takes(S.head(f)), S.walk(S.erase(f), E.e2(fe), S.Arg{q, S.erase.if(Us.wat(E.fls(fe), v), S.erase(S.sb.at(E.e1(fe), v, 0n)))} <> a2(s)), S.Leaf{S.spine(a2(s), S.sub(S.Ap{q, S.erase(f), S.Var{v}}, S.Sb{E.e2(fe), 0n}))}, S.walk(f, E.e1(fe), S.Arg{q, S.sb.at(E.e1(fe), v, 0n)} <> a1(s)), S.Leaf{S.spine(a1(s), S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{E.e1(fe), 0n}))},
        wsim(f, fe, FA{Us.wat(E.fls(fe), v), q, S.sb.at(E.e1(fe), v, 0n)} <> s, G.and.l(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(S.Var{v})), ha), Us.q.ap.l(E.fls(fe), q, f, S.Var{v}, 0n, hq), he,
          Us.and.i(Bool.and(Bool.or(Us.wat(E.fls(fe), v), Bool.not(S.q.live(q))), Bool.pick(Bool, Us.wat(E.fls(fe), v), pt(S.sb.at(E.e1(fe), v, 0n)), E.nv(S.sb.at(E.e1(fe), v, 0n)))), okf(s), Us.and.i(Bool.or(Us.wat(E.fls(fe), v), Bool.not(S.q.live(q))), Bool.pick(Bool, Us.wat(E.fls(fe), v), pt(S.sb.at(E.e1(fe), v, 0n)), E.nv(S.sb.at(E.e1(fe), v, 0n))), arg.fl(q, v, E.fls(fe), Us.q.ap.r(E.fls(fe), q, f, S.Var{v}, 0n, hq)), pk.at(fe, v, he)), hf)),
        lf(S.erase(S.spine(a2(s), S.sub(S.Ap{q, S.erase(f), S.Var{v}}, S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{E.e1(fe), 0n}))),
          (%ea.varr(q, v) : {S.erase(S.spine(a2(s), S.sub(S.Ap{q, S.erase(f), _}, S.Sb{E.e2(fe), 0n}))) == S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{E.e1(fe), 0n}))) : S.Tm}; leaf.e(S.Ap{q, f, S.Var{v}}, fe, s, hq, he, hf))))
    case S.Ap{+q, +f, S.Ref{+r}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Ref{r}), S.erase.dead(S.Ref{r})), nv.arg(S.q.live(q), S.erase(S.Ref{r}), S.erase.dead(S.Ref{r}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Ref{r}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Ref{r}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Ref{r}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Ref{r}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Ann{+y, +z}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Ann{y, z}), S.erase.dead(S.Ann{y, z})), nv.arg(S.q.live(q), S.erase(S.Ann{y, z}), S.erase.dead(S.Ann{y, z}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Ann{y, z}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Ann{y, z}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Ann{y, z}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Ann{y, z}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Let{+l, +y, +z}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Let{l, y, z}), S.erase.dead(S.Let{l, y, z})), nv.arg(S.q.live(q), S.erase(S.Let{l, y, z}), S.erase.dead(S.Let{l, y, z}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Let{l, y, z}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Let{l, y, z}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Let{l, y, z}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Let{l, y, z}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Typ{+y}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Typ{y}), S.erase.dead(S.Typ{y})), nv.arg(S.q.live(q), S.erase(S.Typ{y}), S.erase.dead(S.Typ{y}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Typ{y}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Typ{y}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Typ{y}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Typ{y}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Min{+y, +z}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Min{y, z}), S.erase.dead(S.Min{y, z})), nv.arg(S.q.live(q), S.erase(S.Min{y, z}), S.erase.dead(S.Min{y, z}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Min{y, z}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Min{y, z}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Min{y, z}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Min{y, z}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.All{+l, +y, +z}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.All{l, y, z}), S.erase.dead(S.All{l, y, z})), nv.arg(S.q.live(q), S.erase(S.All{l, y, z}), S.erase.dead(S.All{l, y, z}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.All{l, y, z}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.All{l, y, z}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.All{l, y, z}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.All{l, y, z}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Lam{+l, +y}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Lam{l, y}), S.erase.dead(S.Lam{l, y})), nv.arg(S.q.live(q), S.erase(S.Lam{l, y}), S.erase.dead(S.Lam{l, y}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Lam{l, y}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Lam{l, y}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Lam{l, y}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Lam{l, y}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Ap{+l, +y, +z}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Ap{l, y, z}), S.erase.dead(S.Ap{l, y, z})), nv.arg(S.q.live(q), S.erase(S.Ap{l, y, z}), S.erase.dead(S.Ap{l, y, z}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Ap{l, y, z}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Ap{l, y, z}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Ap{l, y, z}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Ap{l, y, z}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Sig{+l, +y, +z}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Sig{l, y, z}), S.erase.dead(S.Sig{l, y, z})), nv.arg(S.q.live(q), S.erase(S.Sig{l, y, z}), S.erase.dead(S.Sig{l, y, z}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Sig{l, y, z}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Sig{l, y, z}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Sig{l, y, z}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Sig{l, y, z}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Tup{+l, +y, +z}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Tup{l, y, z}), S.erase.dead(S.Tup{l, y, z})), nv.arg(S.q.live(q), S.erase(S.Tup{l, y, z}), S.erase.dead(S.Tup{l, y, z}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Tup{l, y, z}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Tup{l, y, z}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Tup{l, y, z}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Tup{l, y, z}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Prj{+y}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Prj{y}), S.erase.dead(S.Prj{y})), nv.arg(S.q.live(q), S.erase(S.Prj{y}), S.erase.dead(S.Prj{y}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Prj{y}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Prj{y}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Prj{y}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Prj{y}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Enu{+ks}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Enu{ks}), S.erase.dead(S.Enu{ks})), nv.arg(S.q.live(q), S.erase(S.Enu{ks}), S.erase.dead(S.Enu{ks}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Enu{ks}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Enu{ks}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Enu{ks}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Enu{ks}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Lab{+l}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Lab{l}), S.erase.dead(S.Lab{l})), nv.arg(S.q.live(q), S.erase(S.Lab{l}), S.erase.dead(S.Lab{l}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Lab{l}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Lab{l}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Lab{l}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Lab{l}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Mat{+l, +y, +z}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Mat{l, y, z}), S.erase.dead(S.Mat{l, y, z})), nv.arg(S.q.live(q), S.erase(S.Mat{l, y, z}), S.erase.dead(S.Mat{l, y, z}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Mat{l, y, z}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Mat{l, y, z}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Mat{l, y, z}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Mat{l, y, z}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Efq{}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Efq{}), S.erase.dead(S.Efq{})), nv.arg(S.q.live(q), S.erase(S.Efq{}), S.erase.dead(S.Efq{}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Efq{}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Efq{}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Efq{}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Efq{}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Eql{+y, +z, +o}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Eql{y, z, o}), S.erase.dead(S.Eql{y, z, o})), nv.arg(S.q.live(q), S.erase(S.Eql{y, z, o}), S.erase.dead(S.Eql{y, z, o}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Eql{y, z, o}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Eql{y, z, o}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Eql{y, z, o}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Eql{y, z, o}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Rfl{}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Rfl{}), S.erase.dead(S.Rfl{})), nv.arg(S.q.live(q), S.erase(S.Rfl{}), S.erase.dead(S.Rfl{}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Rfl{}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Rfl{}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Rfl{}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Rfl{}}, fe, s, hq, he, hf))
    case S.Ap{+q, +f, S.Rwt{+y, +z, +o}} +s:
      %walk.nv(q, S.erase(f), E.e2(fe), a2(s), S.erase.arg(S.q.live(q), S.erase(S.Rwt{y, z, o}), S.erase.dead(S.Rwt{y, z, o})), nv.arg(S.q.live(q), S.erase(S.Rwt{y, z, o}), S.erase.dead(S.Rwt{y, z, o}), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, S.Rwt{y, z, o}}, E.e1(fe), a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, S.Rwt{y, z, o}}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Rwt{y, z, o}}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ap{q, f, S.Rwt{y, z, o}}, fe, s, hq, he, hf))
    case S.Var{+i} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Var{i}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Var{i}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Var{i}, fe, s, hq, he, hf))
    case S.Ref{+r} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ref{r}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ref{r}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ref{r}, fe, s, hq, he, hf))
    case S.Ann{+y, +z} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ann{y, z}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ann{y, z}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Ann{y, z}, fe, s, hq, he, hf))
    case S.Let{+l, +y, +z} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Let{l, y, z}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Let{l, y, z}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Let{l, y, z}, fe, s, hq, he, hf))
    case S.Typ{+y} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Typ{y}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Typ{y}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Typ{y}, fe, s, hq, he, hf))
    case S.Min{+y, +z} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Min{y, z}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Min{y, z}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Min{y, z}, fe, s, hq, he, hf))
    case S.All{+l, +y, +z} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.All{l, y, z}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.All{l, y, z}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.All{l, y, z}, fe, s, hq, he, hf))
    case S.Sig{+l, +y, +z} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Sig{l, y, z}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Sig{l, y, z}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Sig{l, y, z}, fe, s, hq, he, hf))
    case S.Tup{+l, +y, +z} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Tup{l, y, z}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Tup{l, y, z}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Tup{l, y, z}, fe, s, hq, he, hf))
    case S.Enu{+ks} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Enu{ks}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Enu{ks}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Enu{ks}, fe, s, hq, he, hf))
    case S.Lab{+l} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Lab{l}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Lab{l}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Lab{l}, fe, s, hq, he, hf))
    case S.Eql{+y, +z, +o} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Eql{y, z, o}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Eql{y, z, o}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Eql{y, z, o}, fe, s, hq, he, hf))
    case S.Rfl{} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Rfl{}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Rfl{}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Rfl{}, fe, s, hq, he, hf))
    case S.Rwt{+y, +z, +o} +s:
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Rwt{y, z, o}), S.Sb{E.e2(fe), 0n}))), S.erase(S.spine(a1(s), S.sub(S.Rwt{y, z, o}, S.Sb{E.e1(fe), 0n}))), leaf.e(S.Rwt{y, z, o}, fe, s, hq, he, hf))

# A call
# ------

# the arguments of a call, each with the flag of a live one
def fargs(t: S.Tm, fx: List<&2, FA>) -> List<&2, FA>:
  match t:
    case S.Ap{+q, f, x}:
      fargs(f, FA{S.q.live(q), q, x} <> fx)
    case u:
      fx

def ar1(t: S.Tm, +fx: List<&2, FA>) -> {a1(fargs(t, fx)) == S.args(t, a1(fx)) : List<&2, S.Arg>}:
  match t:
    case S.Ap{+l, +y, +z}:
      ar1(y, FA{S.q.live(l), l, z} <> fx)
    case S.Var{+i}:
      {==}
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

# a dead argument of a closed call is forgotten whole
def ea.ei(l: Bool, +x: S.Tm, nx: {E.nv(x) == True{} : Bool}) -> {S.erase.arg(l, S.erase(x), S.erase.dead(x)) == S.erase.if(l, S.erase(x)) : S.Tm}:
  match l:
    case True{}:
      {==}
    case False{}:
      E.d.rfl(x, nx)

def ei.ea(+l: Bool, +x: S.Tm, nx: {E.nv(x) == True{} : Bool}) -> {S.erase.if(l, S.erase(x)) == S.erase.arg(l, S.erase(x), S.erase.dead(x)) : S.Tm}:
  Equal.sym(S.Tm, S.erase.arg(l, S.erase(x), S.erase.dead(x)), S.erase.if(l, S.erase(x)), ea.ei(l, x, nx))

def ar2(+t: S.Tm, +fx: List<&2, FA>, +hc: {Cl.cl(t, 0n) == True{} : Bool}) -> {a2(fargs(t, fx)) == S.args(S.erase(t), a2(fx)) : List<&2, S.Arg>}:
  match t:
    case S.Ap{+l, +y, +z}:
      %ei.ea(S.q.live(l), z, E.cl.nv(z, G.and.r(Cl.cl(y, 0n), Cl.cl(z, 0n), hc))) : {a2(fargs(y, FA{S.q.live(l), l, z} <> fx)) == S.args(S.erase(y), S.Arg{l, _} <> a2(fx)) : List<&2, S.Arg>}
      ar2(y, FA{S.q.live(l), l, z} <> fx, G.and.l(Cl.cl(y, 0n), Cl.cl(z, 0n), hc))
    case S.Var{+i}:
      {==}
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

def fa.ok(+t: S.Tm, +fx: List<&2, FA>, +hc: {Cl.cl(t, 0n) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {okf(fargs(t, fx)) == True{} : Bool}:
  match t:
    case S.Ap{+l, +y, +z}:
      fa.ok(y, FA{S.q.live(l), l, z} <> fx, G.and.l(Cl.cl(y, 0n), Cl.cl(z, 0n), hc),
        Us.and.i(Bool.and(Bool.or(S.q.live(l), Bool.not(S.q.live(l))), Bool.pick(Bool, S.q.live(l), pt(z), E.nv(z))), okf(fx),
          Us.and.i(Bool.or(S.q.live(l), Bool.not(S.q.live(l))), Bool.pick(Bool, S.q.live(l), pt(z), E.nv(z)), lnl(S.q.live(l)), pk.cl(S.q.live(l), z, G.and.r(Cl.cl(y, 0n), Cl.cl(z, 0n), hc))),
          hf))
    case S.Var{+i}:
      hf
    case S.Ref{+r}:
      hf
    case S.Ann{+y, +z}:
      hf
    case S.Let{+l, +y, +z}:
      hf
    case S.Typ{+y}:
      hf
    case S.Min{+y, +z}:
      hf
    case S.All{+l, +y, +z}:
      hf
    case S.Lam{+l, +y}:
      hf
    case S.Sig{+l, +y, +z}:
      hf
    case S.Tup{+l, +y, +z}:
      hf
    case S.Prj{+y}:
      hf
    case S.Enu{+ks}:
      hf
    case S.Lab{+l}:
      hf
    case S.Mat{+l, +y, +z}:
      hf
    case S.Efq{}:
      hf
    case S.Eql{+y, +z, +o}:
      hf
    case S.Rfl{}:
      hf
    case S.Rwt{+y, +z, +o}:
      hf

# a def of the erased book
def em(d: Maybe<&2, S.Def>) -> Maybe<&2, S.Def>:
  match d:
    case None{}:
      None{}
    case Some{S.Def{T, v}}:
      Some{S.Def{S.Rfl{}, S.erase(v)}}

def get.e(bk: S.Book, k: Nat) -> {em(List.get(&2, S.Def, bk, k)) == List.get(&2, S.Def, S.erase.book(bk), k) : Maybe<&2, S.Def>}:
  match bk k:
    case Nil{} j:
      {==}
    case Con{S.Def{T, v}, r} 0n:
      {==}
    case Con{S.Def{T, v}, +r} 1n+j:
      get.e(r, j)

def cg2(d: Maybe<&2, S.Def>, +fx: List<&2, FA>, +hd: {K.okd(d) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {ew(S.call.go(em(d), a2(fx))) == ew(S.call.go(d, a1(fx))) : S.W}:
  match d:
    case None{}:
      {==}
    case Some{S.Def{T, +v}}:
      wsim(v, [], fx, K.g.a(v, hd), {==}, {==}, hf)

def ca.e(h: S.Tm, +bk: S.Book, +fx: List<&2, FA>, +gb: {K.gbk(bk) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {ew(S.call.at(S.erase(h), S.erase.book(bk), a2(fx))) == ew(S.call.at(h, bk, a1(fx))) : S.W}:
  match h:
    case S.Ref{+k}:
      %get.e(bk, k) : {ew(S.call.go(_, a2(fx))) == ew(S.call.go(List.get(&2, S.Def, bk, k), a1(fx))) : S.W}
      cg2(List.get(&2, S.Def, bk, k), fx, K.gb.get(bk, k, gb), hf)
    case S.Var{+i}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

# The walk of a closed call in the erased book goes as it does in the book.
def call.e(+bk: S.Book, +t: S.Tm, +gb: {K.gbk(bk) == True{} : Bool}, +hc: {Cl.cl(t, 0n) == True{} : Bool}) -> {ew(S.call(S.erase.book(bk), S.erase(t))) == ew(S.call(bk, t)) : S.W}:
  %Equal.sym(S.Tm, S.head(S.erase(t)), S.erase(S.head(t)), E.hd.e(t)) : {ew(S.call.at(_, S.erase.book(bk), S.args(S.erase(t), []))) == ew(S.call.at(S.head(t), bk, S.args(t, []))) : S.W}
  %ar2(t, [], hc) : {ew(S.call.at(S.erase(S.head(t)), S.erase.book(bk), _)) == ew(S.call.at(S.head(t), bk, S.args(t, []))) : S.W}
  %ar1(t, []) : {ew(S.call.at(S.erase(S.head(t)), S.erase.book(bk), a2(fargs(t, [])))) == ew(S.call.at(S.head(t), bk, _)) : S.W}
  ca.e(S.head(t), bk, fargs(t, []), gb, fa.ok(t, [], hc, {==}))

# A value
# -------

def nd(w: S.W) -> {S.w.need(w) == S.w.need(ew(w)) : Bool}:
  match w:
    case S.Need{}:
      {==}
    case S.Leaf{t}:
      {==}
    case S.Stuck{}:
      {==}

def need.e(+w1: S.W, +w2: S.W, e: {ew(w2) == ew(w1) : S.W}) -> {S.w.need(w1) == S.w.need(w2) : Bool}:
  Equal.trans(Bool, S.w.need(w1), S.w.need(ew(w1)), S.w.need(w2), nd(w1),
    Equal.trans(Bool, S.w.need(ew(w1)), S.w.need(ew(w2)), S.w.need(w2),
      Equal.cong(S.W, Bool, z => S.w.need(z), ew(w1), ew(w2), Equal.sym(S.W, ew(w2), ew(w1), e)),
      Equal.sym(Bool, S.w.need(w2), S.w.need(ew(w2)), nd(w2))))

def arg.val(l: Bool, -x: S.Tm, -bk: S.Book, ih: {S.val(x, False{}, bk) == S.val(S.erase(x), False{}, S.erase.book(bk)) : Bool}) -> {Bool.or(Bool.not(l), S.val(x, False{}, bk)) == Bool.or(Bool.not(l), S.val(S.erase.arg(l, S.erase(x), S.erase.dead(x)), False{}, S.erase.book(bk))) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def if.val(l: Bool, -x: S.Tm, -bk: S.Book, ih: {S.val(x, False{}, bk) == S.val(S.erase(x), False{}, S.erase.book(bk)) : Bool}) -> {Bool.or(Bool.not(l), S.val(x, False{}, bk)) == Bool.or(Bool.not(l), S.val(S.erase.if(l, S.erase(x)), False{}, S.erase.book(bk))) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

# A closed term is a value where its erasure is, in the erased book.
def vl(+t: S.Tm, +m: Bool, +bk: S.Book, +gb: {K.gbk(bk) == True{} : Bool}, +hc: {Cl.cl(t, 0n) == True{} : Bool}) -> {S.val(t, m, bk) == S.val(S.erase(t), m, S.erase.book(bk)) : Bool}:
  match t m:
    case S.Ap{+q, +f, +x} True{}:
      K.c.and(S.val(f, True{}, bk), S.val(S.erase(f), True{}, S.erase.book(bk)), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), Bool.or(Bool.not(S.q.live(q)), S.val(S.erase.arg(S.q.live(q), S.erase(x), S.erase.dead(x)), False{}, S.erase.book(bk))),
        vl(f, True{}, bk, gb, G.and.l(Cl.cl(f, 0n), Cl.cl(x, 0n), hc)),
        arg.val(S.q.live(q), x, bk, vl(x, False{}, bk, gb, G.and.r(Cl.cl(f, 0n), Cl.cl(x, 0n), hc))))
    case S.Var{+i} True{}:
      {==}
    case S.Ref{+r} True{}:
      {==}
    case S.Ann{+y, +z} True{}:
      {==}
    case S.Let{+l, +y, +z} True{}:
      {==}
    case S.Typ{+y} True{}:
      {==}
    case S.Min{+y, +z} True{}:
      {==}
    case S.All{+l, +y, +z} True{}:
      {==}
    case S.Lam{+l, +y} True{}:
      {==}
    case S.Sig{+l, +y, +z} True{}:
      {==}
    case S.Tup{+l, +y, +z} True{}:
      {==}
    case S.Prj{+y} True{}:
      {==}
    case S.Enu{+ks} True{}:
      {==}
    case S.Lab{+l} True{}:
      {==}
    case S.Mat{+l, +y, +z} True{}:
      {==}
    case S.Efq{} True{}:
      {==}
    case S.Eql{+y, +z, +o} True{}:
      {==}
    case S.Rfl{} True{}:
      {==}
    case S.Rwt{+y, +z, +o} True{}:
      {==}
    case S.Ap{+q, +f, +x} False{}:
      K.c.and(Bool.and(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk))), Bool.and(S.val(S.erase(f), True{}, S.erase.book(bk)), Bool.or(Bool.not(S.q.live(q)), S.val(S.erase.arg(S.q.live(q), S.erase(x), S.erase.dead(x)), False{}, S.erase.book(bk)))), S.w.need(S.call(bk, S.Ap{q, f, x})), S.w.need(S.call(S.erase.book(bk), S.erase(S.Ap{q, f, x}))),
        K.c.and(S.val(f, True{}, bk), S.val(S.erase(f), True{}, S.erase.book(bk)), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), Bool.or(Bool.not(S.q.live(q)), S.val(S.erase.arg(S.q.live(q), S.erase(x), S.erase.dead(x)), False{}, S.erase.book(bk))),
          vl(f, True{}, bk, gb, G.and.l(Cl.cl(f, 0n), Cl.cl(x, 0n), hc)),
          arg.val(S.q.live(q), x, bk, vl(x, False{}, bk, gb, G.and.r(Cl.cl(f, 0n), Cl.cl(x, 0n), hc)))),
        need.e(S.call(bk, S.Ap{q, f, x}), S.call(S.erase.book(bk), S.erase(S.Ap{q, f, x})), call.e(bk, S.Ap{q, f, x}, gb, hc)))
    case S.Ref{+k} False{}:
      need.e(S.call(bk, S.Ref{k}), S.call(S.erase.book(bk), S.Ref{k}), call.e(bk, S.Ref{k}, gb, {==}))
    case S.Tup{+q, +a, +b} False{}:
      K.c.and(Bool.or(Bool.not(S.q.live(q)), S.val(a, False{}, bk)), Bool.or(Bool.not(S.q.live(q)), S.val(S.erase.if(S.q.live(q), S.erase(a)), False{}, S.erase.book(bk))), S.val(b, False{}, bk), S.val(S.erase(b), False{}, S.erase.book(bk)),
        if.val(S.q.live(q), a, bk, vl(a, False{}, bk, gb, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), hc))),
        vl(b, False{}, bk, gb, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), hc)))
    case S.Var{+i} False{}:
      {==}
    case S.Ann{+y, +z} False{}:
      {==}
    case S.Let{+l, +y, +z} False{}:
      {==}
    case S.Typ{+y} False{}:
      {==}
    case S.Min{+y, +z} False{}:
      {==}
    case S.All{+l, +y, +z} False{}:
      {==}
    case S.Lam{+l, +y} False{}:
      {==}
    case S.Sig{+l, +y, +z} False{}:
      {==}
    case S.Prj{+y} False{}:
      {==}
    case S.Enu{+ks} False{}:
      {==}
    case S.Lab{+l} False{}:
      {==}
    case S.Mat{+l, +y, +z} False{}:
      {==}
    case S.Efq{} False{}:
      {==}
    case S.Eql{+y, +z, +o} False{}:
      {==}
    case S.Rfl{} False{}:
      {==}
    case S.Rwt{+y, +z, +o} False{}:
      {==}

# A function on its argument
# --------------------------

def sm(-a: S.Tm, -b: S.Tm, e: {a == b : S.Tm}) -> {Some{a} == Some{b} : Maybe<&2, S.Tm>}:
  %e : {Some{a} == Some{_} : Maybe<&2, S.Tm>}
  {==}

def un(o: Maybe<&2, S.Tm>, d: S.Tm) -> S.Tm:
  match o:
    case None{}:
      d
    case Some{x}:
      x

def inj(-a: S.Tm, -b: S.Tm, e: {Some{a} == Some{b} : Maybe<&2, S.Tm>}) -> {a == b : S.Tm}:
  Equal.cong(Maybe<&2, S.Tm>, S.Tm, c => un(c, a), Some{a}, Some{b}, e)

def IsSome(o: Maybe<&2, S.Tm>) -> Type:
  match o:
    case None{}:
      Empty
    case Some{d}:
      Unit

def IsNone(o: Maybe<&2, S.Tm>) -> Type:
  match o:
    case None{}:
      Unit
    case Some{d}:
      Empty

def sn.no(-X: Type, -d: S.Tm, e: {Some{d} == None{} : Maybe<&2, S.Tm>}) -> X:
  Empty.absurd(X, (%e : IsSome(_); Unit{}))

def ns.no(-X: Type, -d: S.Tm, e: {None{} == Some{d} : Maybe<&2, S.Tm>}) -> X:
  Empty.absurd(X, (%e : IsNone(_); Unit{}))

def eo.if(c: Bool, -u2: S.Tm, -u1: S.Tm, k: {c == True{} : Bool} -> {S.erase(u2) == S.erase(u1) : S.Tm}) -> {S.erase.out(S.step.if(c, u2)) == S.erase.out(S.step.if(c, u1)) : Maybe<&2, S.Tm>}:
  match c:
    case True{}:
      sm(S.erase(u2), S.erase(u1), k({==}))
    case False{}:
      {==}

def sl(w: S.W) -> {S.erase.out(S.step.leaf(w)) == S.step.leaf(ew(w)) : Maybe<&2, S.Tm>}:
  match w:
    case S.Need{}:
      {==}
    case S.Leaf{t}:
      {==}
    case S.Stuck{}:
      {==}

def lo(+w2: S.W, +w1: S.W, e: {ew(w2) == ew(w1) : S.W}) -> {S.erase.out(S.step.leaf(w2)) == S.erase.out(S.step.leaf(w1)) : Maybe<&2, S.Tm>}:
  Equal.trans(Maybe<&2, S.Tm>, S.erase.out(S.step.leaf(w2)), S.step.leaf(ew(w2)), S.erase.out(S.step.leaf(w1)), sl(w2),
    Equal.trans(Maybe<&2, S.Tm>, S.step.leaf(ew(w2)), S.step.leaf(ew(w1)), S.erase.out(S.step.leaf(w1)),
      Equal.cong(S.W, Maybe<&2, S.Tm>, z => S.step.leaf(z), ew(w2), ew(w1), e),
      Equal.sym(Maybe<&2, S.Tm>, S.erase.out(S.step.leaf(w1)), S.step.leaf(ew(w1)), sl(w1))))

# a function that fires on neither an argument nor nothing
def fnone(l: Bool, -g: S.Tm, -q: S.Q, -bk: S.Book, -y: S.Tm, ny: {S.fire(g, q, y, bk) == None{} : Maybe<&2, S.Tm>}, nr: {S.fire(g, q, S.Rfl{}, bk) == None{} : Maybe<&2, S.Tm>}) -> {S.erase.out(S.fire(g, q, S.erase.if(l, y), bk)) == None{} : Maybe<&2, S.Tm>}:
  match l:
    case True{}:
      %Equal.sym(Maybe<&2, S.Tm>, S.fire(g, q, y, bk), None{}, ny) : {S.erase.out(_) == None{} : Maybe<&2, S.Tm>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, S.Tm>, S.fire(g, q, S.Rfl{}, bk), None{}, nr) : {S.erase.out(_) == None{} : Maybe<&2, S.Tm>}
      {==}

# a match on a pair
def prj.e(q: S.Q, +r: S.Q, +h: S.Tm, +a: S.Tm, +b: S.Tm, -bk: S.Book, +ca: {Cl.cl(a, 0n) == True{} : Bool}) -> {S.erase.out(S.fire(S.Prj{S.erase(h)}, q, S.erase.if(S.q.live(q), S.erase(S.Tup{r, a, b})), S.erase.book(bk))) == S.erase.out(S.fire(S.Prj{h}, q, S.Tup{r, a, b}, bk)) : Maybe<&2, S.Tm>}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      sm(S.erase(S.Ap{S.Q1{}, S.Ap{S.q.fld(r, S.Q1{}), S.erase(h), S.erase.if(S.q.live(r), S.erase(a))}, S.erase(b)}), S.erase(S.Ap{S.Q1{}, S.Ap{S.q.fld(r, S.Q1{}), h, a}, b}),
        T.e2(u => w => S.Ap{S.Q1{}, u, w}, S.erase(S.Ap{S.q.fld(r, S.Q1{}), S.erase(h), S.erase.if(S.q.live(r), S.erase(a))}), S.erase(S.Ap{S.q.fld(r, S.Q1{}), h, a}), S.erase(S.erase(b)), S.erase(b),
          T.e2(u => w => S.Ap{S.q.fld(r, S.Q1{}), u, w}, S.erase(S.erase(h)), S.erase(h), S.erase.arg(S.q.live(S.q.fld(r, S.Q1{})), S.erase(S.erase.if(S.q.live(r), S.erase(a))), S.erase.dead(S.erase.if(S.q.live(r), S.erase(a)))), S.erase.arg(S.q.live(S.q.fld(r, S.Q1{})), S.erase(a), S.erase.dead(a)),
            E.idem(h), arg.e(S.q.live(r), S.q.fld(r, S.Q1{}), a, fld.o(r, S.Q1{}), pk.cl(S.q.live(r), a, ca))),
          E.idem(b)))
    case S.Q2{}:
      sm(S.erase(S.Ap{S.Q2{}, S.Ap{S.q.fld(r, S.Q2{}), S.erase(h), S.erase.if(S.q.live(r), S.erase(a))}, S.erase(b)}), S.erase(S.Ap{S.Q2{}, S.Ap{S.q.fld(r, S.Q2{}), h, a}, b}),
        T.e2(u => w => S.Ap{S.Q2{}, u, w}, S.erase(S.Ap{S.q.fld(r, S.Q2{}), S.erase(h), S.erase.if(S.q.live(r), S.erase(a))}), S.erase(S.Ap{S.q.fld(r, S.Q2{}), h, a}), S.erase(S.erase(b)), S.erase(b),
          T.e2(u => w => S.Ap{S.q.fld(r, S.Q2{}), u, w}, S.erase(S.erase(h)), S.erase(h), S.erase.arg(S.q.live(S.q.fld(r, S.Q2{})), S.erase(S.erase.if(S.q.live(r), S.erase(a))), S.erase.dead(S.erase.if(S.q.live(r), S.erase(a)))), S.erase.arg(S.q.live(S.q.fld(r, S.Q2{})), S.erase(a), S.erase.dead(a)),
            E.idem(h), arg.e(S.q.live(r), S.q.fld(r, S.Q2{}), a, fld.o(r, S.Q2{}), pk.cl(S.q.live(r), a, ca))),
          E.idem(b)))

def pk.e(c: Bool, -a2: S.Tm, -b2: S.Tm, -a1: S.Tm, -b1: S.Tm, ea: {S.erase(a2) == S.erase(a1) : S.Tm}, eb: {S.erase(b2) == S.erase(b1) : S.Tm}) -> {S.erase.out(S.step.if(True{}, Bool.pick(S.Tm, c, a2, b2))) == S.erase.out(S.step.if(True{}, Bool.pick(S.Tm, c, a1, b1))) : Maybe<&2, S.Tm>}:
  match c:
    case True{}:
      sm(S.erase(a2), S.erase(a1), ea)
    case False{}:
      sm(S.erase(b2), S.erase(b1), eb)

# a match on a label
def mat.e(q: S.Q, +k: Nat, +h: S.Tm, +mm: S.Tm, +j: Nat, -bk: S.Book) -> {S.erase.out(S.fire(S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.if(S.q.live(q), S.Lab{j}), S.erase.book(bk))) == S.erase.out(S.fire(S.Mat{k, h, mm}, q, S.Lab{j}, bk)) : Maybe<&2, S.Tm>}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      pk.e(Nat.is_eq(j, k), S.erase(h), S.Ap{S.Q1{}, S.erase(mm), S.Lab{j}}, h, S.Ap{S.Q1{}, mm, S.Lab{j}}, E.idem(h), T.e1(u => S.Ap{S.Q1{}, u, S.Lab{j}}, S.erase(S.erase(mm)), S.erase(mm), E.idem(mm)))
    case S.Q2{}:
      pk.e(Nat.is_eq(j, k), S.erase(h), S.Ap{S.Q2{}, S.erase(mm), S.Lab{j}}, h, S.Ap{S.Q2{}, mm, S.Lab{j}}, E.idem(h), T.e1(u => S.Ap{S.Q2{}, u, S.Lab{j}}, S.erase(S.erase(mm)), S.erase(mm), E.idem(mm)))

# A good function on a closed argument fires in the erased book as in the
# book.
def fire.e(+f: S.Tm, +q: S.Q, +x: S.Tm, +bk: S.Book, +gb: {K.gbk(bk) == True{} : Bool}, +gf: {K.good(f) == True{} : Bool}, +cx: {Cl.cl(x, 0n) == True{} : Bool}) -> {S.erase.out(S.fire(S.erase(f), q, S.erase.if(S.q.live(q), S.erase(x)), S.erase.book(bk))) == S.erase.out(S.fire(f, q, x, bk)) : Maybe<&2, S.Tm>}:
  match f x:
    case S.Lam{+p, +g} +y:
      %lam.c(S.q.live(q), p, q, y, lnl(S.q.live(q))) : {S.erase.out(S.step.if(_, S.inst(S.erase(g), S.erase.if(S.q.live(q), S.erase(y))))) == S.erase.out(S.step.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(y))), S.inst(g, y))) : Maybe<&2, S.Tm>}
      eo.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(y))), S.inst(S.erase(g), S.erase.if(S.q.live(q), S.erase(y))), S.inst(g, y),
        ec => E.subl(g, [E.FE{S.q.live(q), y}], 0n,
          Us.and.i(Bool.or(S.q.live(q), Nat.is_eq(Us.cu(True{}, g, 0n), 0n)), True{},
            lam.q(S.q.live(q), p, q, S.uses(g, 0n), G.and.l(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(y)), ec), G.and.l(S.q.allows(p, S.uses(g, 0n)), S.affine(g), K.g.a(S.Lam{p, g}, gf)), lnl(S.q.live(q))),
            {==}),
          Us.and.i(Bool.or(S.q.live(q), E.nv(y)), True{}, Us.or.r(S.q.live(q), E.nv(y), E.cl.nv(y, cx)), {==})))
    case S.Prj{+h} S.Tup{+r, +a, +b}:
      prj.e(q, r, h, a, b, bk, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), cx))
    case S.Prj{+h} S.Var{+i}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Var{i}), {==}, {==})
    case S.Prj{+h} S.Ref{+r}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Ref{r}), {==}, {==})
    case S.Prj{+h} S.Ann{+y, +z}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Ann{y, z}), {==}, {==})
    case S.Prj{+h} S.Let{+l, +y, +z}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Let{l, y, z}), {==}, {==})
    case S.Prj{+h} S.Typ{+y}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Typ{y}), {==}, {==})
    case S.Prj{+h} S.Min{+y, +z}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Min{y, z}), {==}, {==})
    case S.Prj{+h} S.All{+l, +y, +z}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.All{l, y, z}), {==}, {==})
    case S.Prj{+h} S.Lam{+l, +y}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Lam{l, y}), {==}, {==})
    case S.Prj{+h} S.Ap{+l, +y, +z}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Ap{l, y, z}), {==}, {==})
    case S.Prj{+h} S.Sig{+l, +y, +z}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Sig{l, y, z}), {==}, {==})
    case S.Prj{+h} S.Prj{+y}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Prj{y}), {==}, {==})
    case S.Prj{+h} S.Enu{+ks}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Enu{ks}), {==}, {==})
    case S.Prj{+h} S.Lab{+l}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Lab{l}), {==}, {==})
    case S.Prj{+h} S.Mat{+l, +y, +z}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Mat{l, y, z}), {==}, {==})
    case S.Prj{+h} S.Efq{}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Efq{}), {==}, {==})
    case S.Prj{+h} S.Eql{+y, +z, +o}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Eql{y, z, o}), {==}, {==})
    case S.Prj{+h} S.Rfl{}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Rfl{}), {==}, {==})
    case S.Prj{+h} S.Rwt{+y, +z, +o}:
      fnone(S.q.live(q), S.Prj{S.erase(h)}, q, S.erase.book(bk), S.erase(S.Rwt{y, z, o}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Lab{+j}:
      mat.e(q, k, h, mm, j, bk)
    case S.Mat{+k, +h, +mm} S.Var{+i}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Var{i}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Ref{+r}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Ref{r}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Ann{+y, +z}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Ann{y, z}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Let{+l, +y, +z}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Let{l, y, z}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Typ{+y}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Typ{y}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Min{+y, +z}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Min{y, z}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.All{+l, +y, +z}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.All{l, y, z}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Lam{+l, +y}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Lam{l, y}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Ap{+l, +y, +z}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Ap{l, y, z}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Sig{+l, +y, +z}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Sig{l, y, z}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Tup{+l, +y, +z}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Tup{l, y, z}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Prj{+y}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Prj{y}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Enu{+ks}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Enu{ks}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Mat{+l, +y, +z}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Mat{l, y, z}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Efq{}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Efq{}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Eql{+y, +z, +o}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Eql{y, z, o}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Rfl{}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Rfl{}), {==}, {==})
    case S.Mat{+k, +h, +mm} S.Rwt{+y, +z, +o}:
      fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.book(bk), S.erase(S.Rwt{y, z, o}), {==}, {==})
    case S.Ref{+k} +y:
      %ea.ei(S.q.live(q), y, E.cl.nv(y, cx)) : {S.erase.out(S.step.leaf(S.call(S.erase.book(bk), S.Ap{q, S.Ref{k}, _}))) == S.erase.out(S.step.leaf(S.call(bk, S.Ap{q, S.Ref{k}, y}))) : Maybe<&2, S.Tm>}
      lo(S.call(S.erase.book(bk), S.erase(S.Ap{q, S.Ref{k}, y})), S.call(bk, S.Ap{q, S.Ref{k}, y}), call.e(bk, S.Ap{q, S.Ref{k}, y}, gb, cx))
    case S.Ap{+p, +g, +z} +y:
      %ea.ei(S.q.live(q), y, E.cl.nv(y, cx)) : {S.erase.out(S.step.leaf(S.call(S.erase.book(bk), S.Ap{q, S.erase(S.Ap{p, g, z}), _}))) == S.erase.out(S.step.leaf(S.call(bk, S.Ap{q, S.Ap{p, g, z}, y}))) : Maybe<&2, S.Tm>}
      lo(S.call(S.erase.book(bk), S.erase(S.Ap{q, S.Ap{p, g, z}, y})), S.call(bk, S.Ap{q, S.Ap{p, g, z}, y}), call.e(bk, S.Ap{q, S.Ap{p, g, z}, y}, gb, Us.and.i(Cl.cl(S.Ap{p, g, z}, 0n), Cl.cl(y, 0n), K.g.c(S.Ap{p, g, z}, gf), cx)))
    case S.Var{+i} x2:
      {==}
    case S.Ann{+y, +z} x2:
      {==}
    case S.Let{+l, +y, +z} x2:
      {==}
    case S.Typ{+y} x2:
      {==}
    case S.Min{+y, +z} x2:
      {==}
    case S.All{+l, +y, +z} x2:
      {==}
    case S.Sig{+l, +y, +z} x2:
      {==}
    case S.Tup{+l, +y, +z} x2:
      {==}
    case S.Enu{+ks} x2:
      {==}
    case S.Lab{+l} x2:
      {==}
    case S.Efq{} x2:
      {==}
    case S.Eql{+y, +z, +o} x2:
      {==}
    case S.Rfl{} x2:
      {==}
    case S.Rwt{+y, +z, +o} x2:
      {==}

# A step
# ------

def c.ei(-l: Bool, -a: S.Tm, -b: S.Tm, e: {a == b : S.Tm}) -> {S.erase.if(l, a) == S.erase.if(l, b) : S.Tm}:
  %e : {S.erase.if(l, a) == S.erase.if(l, _) : S.Tm}
  {==}

# terms that agree, erased, are one dead argument
def dE(+y2: S.Tm, +y1: S.Tm, ey: {S.erase(y2) == S.erase(y1) : S.Tm}) -> {S.erase.dead(y2) == S.erase.dead(y1) : S.Tm}:
  Equal.trans(S.Tm, S.erase.dead(y2), S.erase.dead(S.erase(y2)), S.erase.dead(y1), Equal.sym(S.Tm, S.erase.dead(S.erase(y2)), S.erase.dead(y2), E.d.e(y2)),
    Equal.trans(S.Tm, S.erase.dead(S.erase(y2)), S.erase.dead(S.erase(y1)), S.erase.dead(y1), Equal.cong(S.Tm, S.Tm, z => S.erase.dead(z), S.erase(y2), S.erase(y1), ey), E.d.e(y1)))

def ea.c(-l: Bool, +y2: S.Tm, +y1: S.Tm, +ey: {S.erase(y2) == S.erase(y1) : S.Tm}) -> {S.erase.arg(l, S.erase(y2), S.erase.dead(y2)) == S.erase.arg(l, S.erase(y1), S.erase.dead(y1)) : S.Tm}:
  c.arg(l, S.erase(y2), S.erase(y1), S.erase.dead(y2), S.erase.dead(y1), ey, dE(y2, y1, ey))

# a live part, not yet a value, in the term and in its erasure
def wx.e(l: Bool, -x: S.Tm, -bk: S.Book, ih: {S.val(x, False{}, bk) == S.val(S.erase(x), False{}, S.erase.book(bk)) : Bool}) -> {Bool.and(l, Bool.not(S.val(x, False{}, bk))) == Bool.and(l, Bool.not(S.val(S.erase.if(l, S.erase(x)), False{}, S.erase.book(bk)))) : Bool}:
  match l:
    case True{}:
      %ih : {Bool.not(S.val(x, False{}, bk)) == Bool.not(_) : Bool}
      {==}
    case False{}:
      {==}

# the step of a live part: its erasure's
def st.arg(+q: S.Q, +x: S.Tm, -bk: S.Book, +cx: {Cl.cl(x, 0n) == True{} : Bool}, ax: {Bool.or(Bool.not(S.q.live(q)), S.affine(x)) == True{} : Bool}, +lq: {S.q.live(q) == True{} : Bool}, ih: {K.good(x) == True{} : Bool} -> {S.erase.out(S.step(S.erase(x), False{}, S.erase.book(bk))) == S.erase.out(S.step(x, False{}, bk)) : Maybe<&2, S.Tm>}) -> {S.erase.out(S.step(S.erase.if(S.q.live(q), S.erase(x)), False{}, S.erase.book(bk))) == S.erase.out(S.step(x, False{}, bk)) : Maybe<&2, S.Tm>}:
  %Equal.sym(Bool, S.q.live(q), True{}, lq) : {S.erase.out(S.step(S.erase.if(_, S.erase(x)), False{}, S.erase.book(bk))) == S.erase.out(S.step(x, False{}, bk)) : Maybe<&2, S.Tm>}
  ih(K.g.i(x, cx, K.or.strip(S.q.live(q), S.affine(x), lq, ax)))

def Tap(sf2: Maybe<&2, S.Tm>, sf1: Maybe<&2, S.Tm>, +vf: Bool, +wx: Bool, sx2: Maybe<&2, S.Tm>, sx1: Maybe<&2, S.Tm>, +q: S.Q, f2: S.Tm, f1: S.Tm, x2: S.Tm, x1: S.Tm, bk2: S.Book, bk1: S.Book) -> Type:
  {S.erase.out(S.step.ap(sf2, vf, wx, sx2, q, f2, x2, bk2)) == S.erase.out(S.step.ap(sf1, vf, wx, sx1, q, f1, x1, bk1)) : Maybe<&2, S.Tm>}

def ap.e(sf2: Maybe<&2, S.Tm>, sf1: Maybe<&2, S.Tm>, vf: Bool, wx: Bool, sx2: Maybe<&2, S.Tm>, sx1: Maybe<&2, S.Tm>, +q: S.Q, -f2: S.Tm, -f1: S.Tm, -x2: S.Tm, -x1: S.Tm, -bk2: S.Book, -bk1: S.Book, esf: {S.erase.out(sf2) == S.erase.out(sf1) : Maybe<&2, S.Tm>}, hx: {wx == True{} : Bool} -> {S.erase.out(sx2) == S.erase.out(sx1) : Maybe<&2, S.Tm>}, efire: {S.erase.out(S.fire(f2, q, x2, bk2)) == S.erase.out(S.fire(f1, q, x1, bk1)) : Maybe<&2, S.Tm>}, ef: {S.erase(f2) == S.erase(f1) : S.Tm}, xa: {S.erase.arg(S.q.live(q), S.erase(x2), S.erase.dead(x2)) == S.erase.arg(S.q.live(q), S.erase(x1), S.erase.dead(x1)) : S.Tm}) -> Tap(sf2, sf1, vf, wx, sx2, sx1, q, f2, f1, x2, x1, bk2, bk1):
  match sf2 sf1 vf wx sx2 sx1:
    case Some{+g2} Some{+g1} v w y2 y1:
      sm(S.erase(S.Ap{q, g2, x2}), S.erase(S.Ap{q, g1, x1}), T.e2(u => w0 => S.Ap{q, u, w0}, S.erase(g2), S.erase(g1), S.erase.arg(S.q.live(q), S.erase(x2), S.erase.dead(x2)), S.erase.arg(S.q.live(q), S.erase(x1), S.erase.dead(x1)), inj(S.erase(g2), S.erase(g1), esf), xa))
    case Some{+g2} None{} v w y2 y1:
      sn.no(Tap(Some{g2}, None{}, v, w, y2, y1, q, f2, f1, x2, x1, bk2, bk1), S.erase(g2), esf)
    case None{} Some{+g1} v w y2 y1:
      ns.no(Tap(None{}, Some{g1}, v, w, y2, y1, q, f2, f1, x2, x1, bk2, bk1), S.erase(g1), esf)
    case None{} None{} False{} w y2 y1:
      {==}
    case None{} None{} True{} True{} Some{+y2} Some{+y1}:
      sm(S.erase(S.Ap{q, f2, y2}), S.erase(S.Ap{q, f1, y1}), T.e2(u => w0 => S.Ap{q, u, w0}, S.erase(f2), S.erase(f1), S.erase.arg(S.q.live(q), S.erase(y2), S.erase.dead(y2)), S.erase.arg(S.q.live(q), S.erase(y1), S.erase.dead(y1)), ef, ea.c(S.q.live(q), y2, y1, inj(S.erase(y2), S.erase(y1), hx({==})))))
    case None{} None{} True{} True{} Some{+y2} None{}:
      sn.no(Tap(None{}, None{}, True{}, True{}, Some{y2}, None{}, q, f2, f1, x2, x1, bk2, bk1), S.erase(y2), hx({==}))
    case None{} None{} True{} True{} None{} Some{+y1}:
      ns.no(Tap(None{}, None{}, True{}, True{}, None{}, Some{y1}, q, f2, f1, x2, x1, bk2, bk1), S.erase(y1), hx({==}))
    case None{} None{} True{} True{} None{} None{}:
      {==}
    case None{} None{} True{} False{} y2 y1:
      efire

def Tlet(+wv: Bool, sv2: Maybe<&2, S.Tm>, sv1: Maybe<&2, S.Tm>, +c: Bool, +q: S.Q, v2: S.Tm, v1: S.Tm, f2: S.Tm, f1: S.Tm) -> Type:
  {S.erase.out(S.step.let(wv, sv2, c, q, v2, f2)) == S.erase.out(S.step.let(wv, sv1, c, q, v1, f1)) : Maybe<&2, S.Tm>}

def let.e(wv: Bool, sv2: Maybe<&2, S.Tm>, sv1: Maybe<&2, S.Tm>, c: Bool, +q: S.Q, -v2: S.Tm, -v1: S.Tm, -f2: S.Tm, -f1: S.Tm, hv: {wv == True{} : Bool} -> {S.erase.out(sv2) == S.erase.out(sv1) : Maybe<&2, S.Tm>}, hi: {S.erase(S.inst(f2, v2)) == S.erase(S.inst(f1, v1)) : S.Tm}, ef: {S.erase(f2) == S.erase(f1) : S.Tm}) -> Tlet(wv, sv2, sv1, c, q, v2, v1, f2, f1):
  match wv sv2 sv1:
    case True{} Some{+w2} Some{+w1}:
      sm(S.erase(S.Let{q, w2, f2}), S.erase(S.Let{q, w1, f1}), T.e2(u => w0 => S.Let{q, u, w0}, S.erase.if(S.q.live(q), S.erase(w2)), S.erase.if(S.q.live(q), S.erase(w1)), S.erase(f2), S.erase(f1), c.ei(S.q.live(q), S.erase(w2), S.erase(w1), inj(S.erase(w2), S.erase(w1), hv({==}))), ef))
    case True{} Some{+w2} None{}:
      sn.no(Tlet(True{}, Some{w2}, None{}, c, q, v2, v1, f2, f1), S.erase(w2), hv({==}))
    case True{} None{} Some{+w1}:
      ns.no(Tlet(True{}, None{}, Some{w1}, c, q, v2, v1, f2, f1), S.erase(w1), hv({==}))
    case True{} None{} None{}:
      {==}
    case False{} y2 y1:
      eo.if(c, S.inst(f2, v2), S.inst(f1, v1), ec => hi)

# what a let copies or moves, in the term and in its erasure
def let.c(q: S.Q, +v: S.Tm) -> {Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(v)) == Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(S.erase.if(S.q.live(q), S.erase(v)))) : Bool}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      E.de(v)

def let.q(q: S.Q, -n: Nat, al: {S.q.allows(q, n) == True{} : Bool}) -> {Bool.or(S.q.live(q), Nat.is_eq(n, 0n)) == True{} : Bool}:
  match q:
    case S.Q0{}:
      al
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

def Ttup(+wa: Bool, sa2: Maybe<&2, S.Tm>, sa1: Maybe<&2, S.Tm>, sb2: Maybe<&2, S.Tm>, sb1: Maybe<&2, S.Tm>, +q: S.Q, a2: S.Tm, a1: S.Tm, b2: S.Tm, b1: S.Tm) -> Type:
  {S.erase.out(S.step.tup(wa, False{}, sa2, sb2, q, a2, b2)) == S.erase.out(S.step.tup(wa, False{}, sa1, sb1, q, a1, b1)) : Maybe<&2, S.Tm>}

def tup.e(wa: Bool, sa2: Maybe<&2, S.Tm>, sa1: Maybe<&2, S.Tm>, sb2: Maybe<&2, S.Tm>, sb1: Maybe<&2, S.Tm>, +q: S.Q, -a2: S.Tm, -a1: S.Tm, -b2: S.Tm, -b1: S.Tm, ha: {wa == True{} : Bool} -> {S.erase.out(sa2) == S.erase.out(sa1) : Maybe<&2, S.Tm>}, esb: {S.erase.out(sb2) == S.erase.out(sb1) : Maybe<&2, S.Tm>}, ea: {S.erase.if(S.q.live(q), S.erase(a2)) == S.erase.if(S.q.live(q), S.erase(a1)) : S.Tm}, eb: {S.erase(b2) == S.erase(b1) : S.Tm}) -> Ttup(wa, sa2, sa1, sb2, sb1, q, a2, a1, b2, b1):
  match wa sa2 sa1 sb2 sb1:
    case False{} y2 y1 Some{+d2} Some{+d1}:
      sm(S.erase(S.Tup{q, a2, d2}), S.erase(S.Tup{q, a1, d1}), T.e2(u => w0 => S.Tup{q, u, w0}, S.erase.if(S.q.live(q), S.erase(a2)), S.erase.if(S.q.live(q), S.erase(a1)), S.erase(d2), S.erase(d1), ea, inj(S.erase(d2), S.erase(d1), esb)))
    case False{} y2 y1 Some{+d2} None{}:
      sn.no(Ttup(False{}, y2, y1, Some{d2}, None{}, q, a2, a1, b2, b1), S.erase(d2), esb)
    case False{} y2 y1 None{} Some{+d1}:
      ns.no(Ttup(False{}, y2, y1, None{}, Some{d1}, q, a2, a1, b2, b1), S.erase(d1), esb)
    case False{} y2 y1 None{} None{}:
      {==}
    case True{} Some{+c2} Some{+c1} y2 y1:
      sm(S.erase(S.Tup{q, c2, b2}), S.erase(S.Tup{q, c1, b1}), T.e2(u => w0 => S.Tup{q, u, w0}, S.erase.if(S.q.live(q), S.erase(c2)), S.erase.if(S.q.live(q), S.erase(c1)), S.erase(b2), S.erase(b1), c.ei(S.q.live(q), S.erase(c2), S.erase(c1), inj(S.erase(c2), S.erase(c1), ha({==}))), eb))
    case True{} Some{+c2} None{} y2 y1:
      sn.no(Ttup(True{}, Some{c2}, None{}, y2, y1, q, a2, a1, b2, b1), S.erase(c2), ha({==}))
    case True{} None{} Some{+c1} y2 y1:
      ns.no(Ttup(True{}, None{}, Some{c1}, y2, y1, q, a2, a1, b2, b1), S.erase(c1), ha({==}))
    case True{} None{} None{} y2 y1:
      {==}

def rwt.e(se2: Maybe<&2, S.Tm>, se1: Maybe<&2, S.Tm>, -P: S.Tm, +f: S.Tm, he: {S.erase.out(se2) == S.erase.out(se1) : Maybe<&2, S.Tm>}) -> {S.erase.out(S.step.rwt(se2, S.Rfl{}, S.erase(f))) == S.erase.out(S.step.rwt(se1, P, f)) : Maybe<&2, S.Tm>}:
  match se2 se1:
    case Some{+d2} Some{+d1}:
      sm(S.erase(S.Rwt{d2, S.Rfl{}, S.erase(f)}), S.erase(S.Rwt{d1, P, f}), T.e2(u => w0 => S.Rwt{u, S.Rfl{}, w0}, S.erase(d2), S.erase(d1), S.erase(S.erase(f)), S.erase(f), inj(S.erase(d2), S.erase(d1), he), E.idem(f)))
    case Some{+d2} None{}:
      sn.no({S.erase.out(S.step.rwt(Some{d2}, S.Rfl{}, S.erase(f))) == S.erase.out(S.step.rwt(None{}, P, f)) : Maybe<&2, S.Tm>}, S.erase(d2), he)
    case None{} Some{+d1}:
      ns.no({S.erase.out(S.step.rwt(None{}, S.Rfl{}, S.erase(f))) == S.erase.out(S.step.rwt(Some{d1}, P, f)) : Maybe<&2, S.Tm>}, S.erase(d1), he)
    case None{} None{}:
      {==}

def rwt.e2(e0: S.Tm, -P: S.Tm, +f: S.Tm, +bk: S.Book, he: {S.erase.out(S.step(S.erase(e0), False{}, S.erase.book(bk))) == S.erase.out(S.step(e0, False{}, bk)) : Maybe<&2, S.Tm>}) -> {S.erase.out(S.step(S.erase(S.Rwt{e0, P, f}), False{}, S.erase.book(bk))) == S.erase.out(S.step(S.Rwt{e0, P, f}, False{}, bk)) : Maybe<&2, S.Tm>}:
  match e0:
    case S.Rfl{}:
      sm(S.erase(S.erase(f)), S.erase(f), E.idem(f))
    case S.Var{+i}:
      rwt.e(S.step(S.erase(S.Var{i}), False{}, S.erase.book(bk)), S.step(S.Var{i}, False{}, bk), P, f, he)
    case S.Ref{+r}:
      rwt.e(S.step(S.erase(S.Ref{r}), False{}, S.erase.book(bk)), S.step(S.Ref{r}, False{}, bk), P, f, he)
    case S.Ann{+y, +z}:
      rwt.e(S.step(S.erase(S.Ann{y, z}), False{}, S.erase.book(bk)), S.step(S.Ann{y, z}, False{}, bk), P, f, he)
    case S.Let{+l, +y, +z}:
      rwt.e(S.step(S.erase(S.Let{l, y, z}), False{}, S.erase.book(bk)), S.step(S.Let{l, y, z}, False{}, bk), P, f, he)
    case S.Typ{+y}:
      rwt.e(S.step(S.erase(S.Typ{y}), False{}, S.erase.book(bk)), S.step(S.Typ{y}, False{}, bk), P, f, he)
    case S.Min{+y, +z}:
      rwt.e(S.step(S.erase(S.Min{y, z}), False{}, S.erase.book(bk)), S.step(S.Min{y, z}, False{}, bk), P, f, he)
    case S.All{+l, +y, +z}:
      rwt.e(S.step(S.erase(S.All{l, y, z}), False{}, S.erase.book(bk)), S.step(S.All{l, y, z}, False{}, bk), P, f, he)
    case S.Lam{+l, +y}:
      rwt.e(S.step(S.erase(S.Lam{l, y}), False{}, S.erase.book(bk)), S.step(S.Lam{l, y}, False{}, bk), P, f, he)
    case S.Ap{+l, +y, +z}:
      rwt.e(S.step(S.erase(S.Ap{l, y, z}), False{}, S.erase.book(bk)), S.step(S.Ap{l, y, z}, False{}, bk), P, f, he)
    case S.Sig{+l, +y, +z}:
      rwt.e(S.step(S.erase(S.Sig{l, y, z}), False{}, S.erase.book(bk)), S.step(S.Sig{l, y, z}, False{}, bk), P, f, he)
    case S.Tup{+l, +y, +z}:
      rwt.e(S.step(S.erase(S.Tup{l, y, z}), False{}, S.erase.book(bk)), S.step(S.Tup{l, y, z}, False{}, bk), P, f, he)
    case S.Prj{+y}:
      rwt.e(S.step(S.erase(S.Prj{y}), False{}, S.erase.book(bk)), S.step(S.Prj{y}, False{}, bk), P, f, he)
    case S.Enu{+ks}:
      rwt.e(S.step(S.erase(S.Enu{ks}), False{}, S.erase.book(bk)), S.step(S.Enu{ks}, False{}, bk), P, f, he)
    case S.Lab{+l}:
      rwt.e(S.step(S.erase(S.Lab{l}), False{}, S.erase.book(bk)), S.step(S.Lab{l}, False{}, bk), P, f, he)
    case S.Mat{+l, +y, +z}:
      rwt.e(S.step(S.erase(S.Mat{l, y, z}), False{}, S.erase.book(bk)), S.step(S.Mat{l, y, z}, False{}, bk), P, f, he)
    case S.Efq{}:
      rwt.e(S.step(S.erase(S.Efq{}), False{}, S.erase.book(bk)), S.step(S.Efq{}, False{}, bk), P, f, he)
    case S.Eql{+y, +z, +o}:
      rwt.e(S.step(S.erase(S.Eql{y, z, o}), False{}, S.erase.book(bk)), S.step(S.Eql{y, z, o}, False{}, bk), P, f, he)
    case S.Rwt{+y, +z, +o}:
      rwt.e(S.step(S.erase(S.Rwt{y, z, o}), False{}, S.erase.book(bk)), S.step(S.Rwt{y, z, o}, False{}, bk), P, f, he)

def meet.lab.e(-i: Nat, b: S.Tm) -> {S.erase.out(S.meet(S.Lab{i}, S.erase(b))) == S.erase.out(S.meet(S.Lab{i}, b)) : Maybe<&2, S.Tm>}:
  match b:
    case S.Var{+i}:
      {==}
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

def meet.e(a: S.Tm, +b: S.Tm) -> {S.erase.out(S.meet(S.erase(a), S.erase(b))) == S.erase.out(S.meet(a, b)) : Maybe<&2, S.Tm>}:
  match a:
    case S.Lab{+l}:
      meet.lab.e(l, b)
    case S.Var{+i}:
      {==}
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

def Tmin(sa2: Maybe<&2, S.Tm>, sa1: Maybe<&2, S.Tm>, +va: Bool, sb2: Maybe<&2, S.Tm>, sb1: Maybe<&2, S.Tm>, +a: S.Tm, +b: S.Tm) -> Type:
  {S.erase.out(S.step.min(sa2, va, sb2, S.erase(a), S.erase(b))) == S.erase.out(S.step.min(sa1, va, sb1, a, b)) : Maybe<&2, S.Tm>}

def min.e(sa2: Maybe<&2, S.Tm>, sa1: Maybe<&2, S.Tm>, va: Bool, sb2: Maybe<&2, S.Tm>, sb1: Maybe<&2, S.Tm>, +a: S.Tm, +b: S.Tm, esa: {S.erase.out(sa2) == S.erase.out(sa1) : Maybe<&2, S.Tm>}, esb: {S.erase.out(sb2) == S.erase.out(sb1) : Maybe<&2, S.Tm>}) -> Tmin(sa2, sa1, va, sb2, sb1, a, b):
  match sa2 sa1 va sb2 sb1:
    case Some{+c2} Some{+c1} v y2 y1:
      sm(S.erase(S.Min{c2, S.erase(b)}), S.erase(S.Min{c1, b}), T.e2(u => w0 => S.Min{u, w0}, S.erase(c2), S.erase(c1), S.erase(S.erase(b)), S.erase(b), inj(S.erase(c2), S.erase(c1), esa), E.idem(b)))
    case Some{+c2} None{} v y2 y1:
      sn.no(Tmin(Some{c2}, None{}, v, y2, y1, a, b), S.erase(c2), esa)
    case None{} Some{+c1} v y2 y1:
      ns.no(Tmin(None{}, Some{c1}, v, y2, y1, a, b), S.erase(c1), esa)
    case None{} None{} False{} y2 y1:
      {==}
    case None{} None{} True{} Some{+d2} Some{+d1}:
      sm(S.erase(S.Min{S.erase(a), d2}), S.erase(S.Min{a, d1}), T.e2(u => w0 => S.Min{u, w0}, S.erase(S.erase(a)), S.erase(a), S.erase(d2), S.erase(d1), E.idem(a), inj(S.erase(d2), S.erase(d1), esb)))
    case None{} None{} True{} Some{+d2} None{}:
      sn.no(Tmin(None{}, None{}, True{}, Some{d2}, None{}, a, b), S.erase(d2), esb)
    case None{} None{} True{} None{} Some{+d1}:
      ns.no(Tmin(None{}, None{}, True{}, None{}, Some{d1}, a, b), S.erase(d1), esb)
    case None{} None{} True{} None{} None{}:
      meet.e(a, b)

# A good term and its erasure step alike: to terms that agree, their dead
# parts forgotten, or neither steps.
def st(+t: S.Tm, +bk: S.Book, +gb: {K.gbk(bk) == True{} : Bool}, +gt: {K.good(t) == True{} : Bool}) -> {S.erase.out(S.step(S.erase(t), False{}, S.erase.book(bk))) == S.erase.out(S.step(t, False{}, bk)) : Maybe<&2, S.Tm>}:
  match t:
    case S.Ann{+x, +T}:
      sm(S.erase(S.erase(x)), S.erase(x), E.idem(x))
    case S.Ref{+k}:
      lo(S.call(S.erase.book(bk), S.Ref{k}), S.call(bk, S.Ref{k}), call.e(bk, S.Ref{k}, gb, {==}))
    case S.Ap{+q, +f, +x}:
      %ei.ea(S.q.live(q), x, E.cl.nv(x, K.ap.c(q, f, x, gt))) : {S.erase.out(S.step(S.Ap{q, S.erase(f), _}, False{}, S.erase.book(bk))) == S.erase.out(S.step(S.Ap{q, f, x}, False{}, bk)) : Maybe<&2, S.Tm>}
      %vl(f, False{}, bk, gb, K.g.c(f, K.ap.f(q, f, x, gt))) : {S.erase.out(S.step.ap(S.step(S.erase(f), False{}, S.erase.book(bk)), _, Bool.and(S.q.live(q), Bool.not(S.val(S.erase.if(S.q.live(q), S.erase(x)), False{}, S.erase.book(bk)))), S.step(S.erase.if(S.q.live(q), S.erase(x)), False{}, S.erase.book(bk)), q, S.erase(f), S.erase.if(S.q.live(q), S.erase(x)), S.erase.book(bk))) == S.erase.out(S.step(S.Ap{q, f, x}, False{}, bk)) : Maybe<&2, S.Tm>}
      %wx.e(S.q.live(q), x, bk, vl(x, False{}, bk, gb, K.ap.c(q, f, x, gt))) : {S.erase.out(S.step.ap(S.step(S.erase(f), False{}, S.erase.book(bk)), S.val(f, False{}, bk), _, S.step(S.erase.if(S.q.live(q), S.erase(x)), False{}, S.erase.book(bk)), q, S.erase(f), S.erase.if(S.q.live(q), S.erase(x)), S.erase.book(bk))) == S.erase.out(S.step(S.Ap{q, f, x}, False{}, bk)) : Maybe<&2, S.Tm>}
      ap.e(S.step(S.erase(f), False{}, S.erase.book(bk)), S.step(f, False{}, bk), S.val(f, False{}, bk), Bool.and(S.q.live(q), Bool.not(S.val(x, False{}, bk))), S.step(S.erase.if(S.q.live(q), S.erase(x)), False{}, S.erase.book(bk)), S.step(x, False{}, bk), q, S.erase(f), f, S.erase.if(S.q.live(q), S.erase(x)), x, S.erase.book(bk), bk,
        st(f, bk, gb, K.ap.f(q, f, x, gt)),
        ew => st.arg(q, x, bk, K.ap.c(q, f, x, gt), K.ap.a(q, f, x, gt), G.and.l(S.q.live(q), Bool.not(S.val(x, False{}, bk)), ew), gx => st(x, bk, gb, gx)),
        fire.e(f, q, x, bk, gb, K.ap.f(q, f, x, gt), K.ap.c(q, f, x, gt)),
        E.idem(f),
        arg.e(S.q.live(q), q, x, lnl(S.q.live(q)), pk.cl(S.q.live(q), x, K.ap.c(q, f, x, gt))))
    case S.Let{+q, +v, +f}:
      %wx.e(S.q.live(q), v, bk, vl(v, False{}, bk, gb, K.let.cv(q, v, f, gt))) : {S.erase.out(S.step.let(_, S.step(S.erase.if(S.q.live(q), S.erase(v)), False{}, S.erase.book(bk)), Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(S.erase.if(S.q.live(q), S.erase(v)))), q, S.erase.if(S.q.live(q), S.erase(v)), S.erase(f))) == S.erase.out(S.step(S.Let{q, v, f}, False{}, bk)) : Maybe<&2, S.Tm>}
      %let.c(q, v) : {S.erase.out(S.step.let(Bool.and(S.q.live(q), Bool.not(S.val(v, False{}, bk))), S.step(S.erase.if(S.q.live(q), S.erase(v)), False{}, S.erase.book(bk)), _, q, S.erase.if(S.q.live(q), S.erase(v)), S.erase(f))) == S.erase.out(S.step(S.Let{q, v, f}, False{}, bk)) : Maybe<&2, S.Tm>}
      let.e(Bool.and(S.q.live(q), Bool.not(S.val(v, False{}, bk))), S.step(S.erase.if(S.q.live(q), S.erase(v)), False{}, S.erase.book(bk)), S.step(v, False{}, bk), Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(v)), q, S.erase.if(S.q.live(q), S.erase(v)), v, S.erase(f), f,
        ew => st.arg(q, v, bk, K.let.cv(q, v, f, gt), K.let.ov(q, v, f, gt), G.and.l(S.q.live(q), Bool.not(S.val(v, False{}, bk)), ew), gv => st(v, bk, gb, gv)),
        E.subl(f, [E.FE{S.q.live(q), v}], 0n,
          Us.and.i(Bool.or(S.q.live(q), Nat.is_eq(Us.cu(True{}, f, 0n), 0n)), True{}, let.q(q, S.uses(f, 0n), K.let.al(q, v, f, gt)), {==}),
          Us.and.i(Bool.or(S.q.live(q), E.nv(v)), True{}, Us.or.r(S.q.live(q), E.nv(v), E.cl.nv(v, K.let.cv(q, v, f, gt))), {==})),
        E.idem(f))
    case S.Tup{+q, +a, +b}:
      %wx.e(S.q.live(q), a, bk, vl(a, False{}, bk, gb, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Tup{q, a, b}, gt)))) : {S.erase.out(S.step.tup(_, False{}, S.step(S.erase.if(S.q.live(q), S.erase(a)), False{}, S.erase.book(bk)), S.step(S.erase(b), False{}, S.erase.book(bk)), q, S.erase.if(S.q.live(q), S.erase(a)), S.erase(b))) == S.erase.out(S.step(S.Tup{q, a, b}, False{}, bk)) : Maybe<&2, S.Tm>}
      tup.e(Bool.and(S.q.live(q), Bool.not(S.val(a, False{}, bk))), S.step(S.erase.if(S.q.live(q), S.erase(a)), False{}, S.erase.book(bk)), S.step(a, False{}, bk), S.step(S.erase(b), False{}, S.erase.book(bk)), S.step(b, False{}, bk), q, S.erase.if(S.q.live(q), S.erase(a)), a, S.erase(b), b,
        ew => st.arg(q, a, bk, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Tup{q, a, b}, gt)), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b), K.g.a(S.Tup{q, a, b}, gt)), G.and.l(S.q.live(q), Bool.not(S.val(a, False{}, bk)), ew), ga => st(a, bk, gb, ga)),
        st(b, bk, gb, K.g.i(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Tup{q, a, b}, gt)), G.and.r(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b), K.g.a(S.Tup{q, a, b}, gt)))),
        E.if.idem(S.q.live(q), a, E.idem(a)),
        E.idem(b))
    case S.Rwt{+e0, +P, +f}:
      rwt.e2(e0, P, f, bk, st(e0, bk, gb, K.g.i(e0, G.and.l(Cl.cl(e0, 0n), Bool.and(Cl.cl(P, 2n), Cl.cl(f, 0n)), K.g.c(S.Rwt{e0, P, f}, gt)), G.and.l(S.affine(e0), S.affine(f), K.g.a(S.Rwt{e0, P, f}, gt)))))
    case S.Min{+a, +b}:
      %vl(a, False{}, bk, gb, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Min{a, b}, gt))) : {S.erase.out(S.step.min(S.step(S.erase(a), False{}, S.erase.book(bk)), _, S.step(S.erase(b), False{}, S.erase.book(bk)), S.erase(a), S.erase(b))) == S.erase.out(S.step(S.Min{a, b}, False{}, bk)) : Maybe<&2, S.Tm>}
      min.e(S.step(S.erase(a), False{}, S.erase.book(bk)), S.step(a, False{}, bk), S.val(a, False{}, bk), S.step(S.erase(b), False{}, S.erase.book(bk)), S.step(b, False{}, bk), a, b,
        st(a, bk, gb, K.g.i(a, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Min{a, b}, gt)), G.and.l(S.affine(a), S.affine(b), K.g.a(S.Min{a, b}, gt)))),
        st(b, bk, gb, K.g.i(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Min{a, b}, gt)), G.and.r(S.affine(a), S.affine(b), K.g.a(S.Min{a, b}, gt)))))
    case S.Var{+i}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}

# A run
# -----

def ng.e(v: Bool, s2: Maybe<&2, S.Tm>, s1: Maybe<&2, S.Tm>, +t: S.Tm, es: {S.erase.out(s2) == S.erase.out(s1) : Maybe<&2, S.Tm>}) -> {S.erase(S.next.go(v, s2, S.erase(t))) == S.erase(S.next.go(v, s1, t)) : S.Tm}:
  match v s2 s1:
    case False{} Some{+u2} Some{+u1}:
      inj(S.erase(u2), S.erase(u1), es)
    case False{} Some{+u2} None{}:
      sn.no({S.erase(u2) == S.erase(t) : S.Tm}, S.erase(u2), es)
    case False{} None{} Some{+u1}:
      ns.no({S.erase(S.erase(t)) == S.erase(u1) : S.Tm}, S.erase(u1), es)
    case False{} None{} None{}:
      E.idem(t)
    case True{} y2 y1:
      E.idem(t)

# A good term's next term, and its erasure's in the erased book, agree
# once their dead parts are forgotten.
def nx(+bk: S.Book, +t: S.Tm, +gb: {K.gbk(bk) == True{} : Bool}, +gt: {K.good(t) == True{} : Bool}) -> {S.erase(S.next(False{}, S.erase.book(bk), S.erase(t))) == S.erase(S.next(False{}, bk, t)) : S.Tm}:
  %vl(t, False{}, bk, gb, K.g.c(t, gt)) : {S.erase(S.next.go(_, S.step(S.erase(t), False{}, S.erase.book(bk)), S.erase(t))) == S.erase(S.next(False{}, bk, t)) : S.Tm}
  ng.e(S.val(t, False{}, bk), S.step(S.erase(t), False{}, S.erase.book(bk)), S.step(t, False{}, bk), t, st(t, bk, gb, gt))

def dn(v: Bool, +t: S.Tm) -> {S.erase.out(S.done(v, S.erase(t))) == S.erase.out(S.done(v, t)) : Maybe<&2, S.Tm>}:
  match v:
    case True{}:
      sm(S.erase(S.erase(t)), S.erase(t), E.idem(t))
    case False{}:
      {==}

# The erased book is good, and its own erasure.
def good.e(+v: S.Tm, +g: {K.good(v) == True{} : Bool}) -> {K.good(S.erase(v)) == True{} : Bool}:
  K.g.i(S.erase(v), E.cl.e(v, 0n, K.g.c(v, g)), (%E.ae(v) : {_ == True{} : Bool}; K.g.a(v, g)))

def gb.e(bk: S.Book, +gb: {K.gbk(bk) == True{} : Bool}) -> {K.gbk(S.erase.book(bk)) == True{} : Bool}:
  match bk:
    case Nil{}:
      {==}
    case Con{S.Def{T, +v}, +r}:
      Us.and.i(K.good(S.erase(v)), K.gbk(S.erase.book(r)), good.e(v, G.and.l(K.good(v), K.gbk(r), gb)), gb.e(r, G.and.r(K.good(v), K.gbk(r), gb)))

def c.def(-a: S.Tm, -b: S.Tm, -x: List<&2, S.Def>, -y: List<&2, S.Def>, e: {a == b : S.Tm}, f: {x == y : List<&2, S.Def>}) -> {S.Def{S.Rfl{}, a} <> x == S.Def{S.Rfl{}, b} <> y : List<&2, S.Def>}:
  %e : {S.Def{S.Rfl{}, a} <> x == S.Def{S.Rfl{}, _} <> y : List<&2, S.Def>}
  %f : {S.Def{S.Rfl{}, a} <> x == S.Def{S.Rfl{}, a} <> _ : List<&2, S.Def>}
  {==}

def eb.idem(bk: S.Book) -> {S.erase.book(S.erase.book(bk)) == S.erase.book(bk) : List<&2, S.Def>}:
  match bk:
    case Nil{}:
      {==}
    case Con{S.Def{T, +v}, +r}:
      c.def(S.erase(S.erase(v)), S.erase(v), S.erase.book(S.erase.book(r)), S.erase.book(r), E.idem(v), eb.idem(r))

# A good term of a good book answers within n steps what its erasure
# answers in the erased book, their dead parts forgotten. After a step the
# erased book's term is the erasure of none: its run is taken up from its
# own erasure, which is this of the erased book, a step shorter.
def run(+n: Nat, +bk: S.Book, +t: S.Tm, +gb: {K.gbk(bk) == True{} : Bool}, +gt: {K.good(t) == True{} : Bool}) -> {S.erase.out(S.eval(False{}, n, S.erase.book(bk), S.erase(t))) == S.erase.out(S.eval(False{}, n, bk, t)) : Maybe<&2, S.Tm>}:
  match n:
    case 0n:
      %vl(t, False{}, bk, gb, K.g.c(t, gt)) : {S.erase.out(S.done(_, S.erase(t))) == S.erase.out(S.done(S.val(t, False{}, bk), t)) : Maybe<&2, S.Tm>}
      dn(S.val(t, False{}, bk), t)
    case 1n+m:
      Equal.trans(Maybe<&2, S.Tm>, S.erase.out(S.eval(False{}, m, S.erase.book(bk), S.next(False{}, S.erase.book(bk), S.erase(t)))), S.erase.out(S.eval(False{}, m, S.erase.book(bk), S.erase(S.next(False{}, S.erase.book(bk), S.erase(t))))), S.erase.out(S.eval(False{}, m, bk, S.next(False{}, bk, t))),
        Equal.sym(Maybe<&2, S.Tm>, S.erase.out(S.eval(False{}, m, S.erase.book(bk), S.erase(S.next(False{}, S.erase.book(bk), S.erase(t))))), S.erase.out(S.eval(False{}, m, S.erase.book(bk), S.next(False{}, S.erase.book(bk), S.erase(t)))),
          (%eb.idem(bk) : {S.erase.out(S.eval(False{}, m, _, S.erase(S.next(False{}, S.erase.book(bk), S.erase(t))))) == S.erase.out(S.eval(False{}, m, S.erase.book(bk), S.next(False{}, S.erase.book(bk), S.erase(t)))) : Maybe<&2, S.Tm>}; run(m, S.erase.book(bk), S.next(False{}, S.erase.book(bk), S.erase(t)), gb.e(bk, gb), K.next.k(S.erase.book(bk), S.erase(t), gb.e(bk, gb), good.e(t, gt))))),
        Equal.trans(Maybe<&2, S.Tm>, S.erase.out(S.eval(False{}, m, S.erase.book(bk), S.erase(S.next(False{}, S.erase.book(bk), S.erase(t))))), S.erase.out(S.eval(False{}, m, S.erase.book(bk), S.erase(S.next(False{}, bk, t)))), S.erase.out(S.eval(False{}, m, bk, S.next(False{}, bk, t))),
          Equal.cong(S.Tm, Maybe<&2, S.Tm>, z => S.erase.out(S.eval(False{}, m, S.erase.book(bk), z)), S.erase(S.next(False{}, S.erase.book(bk), S.erase(t))), S.erase(S.next(False{}, bk, t)), nx(bk, t, gb, gt)),
          run(m, bk, S.next(False{}, bk, t), gb, K.next.k(bk, t, gb, gt))))

# The law erased, of a book whose bodies are closed and affine.
def erased(+n: Nat, +bk: S.Book, +k: Nat, +gb: {K.gbk(bk) == True{} : Bool}) -> {S.erase.out(S.eval(False{}, n, bk, S.Ref{k})) == S.erase.out(S.eval(False{}, n, S.erase.book(bk), S.Ref{k})) : Maybe<&2, S.Tm>}:
  Equal.sym(Maybe<&2, S.Tm>, S.erase.out(S.eval(False{}, n, S.erase.book(bk), S.Ref{k})), S.erase.out(S.eval(False{}, n, bk, S.Ref{k})), run(n, bk, S.Ref{k}, gb, {==}))

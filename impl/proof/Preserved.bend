import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Sub.bend as U
import ./Inst.bend as I
import ./Subs.bend as B
import ./Par.bend as P
import ./ParSub.bend as PS
import ./Qmin.bend as Q
import ./Conv.bend as K
import ./Equal.bend as Eq
import ./TSub.bend as X
import ./Fit.bend as F
import ./Gen.bend as Gn

# Computing keeps the type (law preserved; upstream's sr): a step from a
# typed term, anywhere in it, ends at a term of the same type. By induction
# on the typing, as upstream: the step is read off the term's form, a step
# inside goes to the parts, and a step that computes is met by generation
# (Gen), what fits a function type (Fit) and typing under a substitution
# (TSub). (Printed by impl/proof/sr.sh, which says how.)

# Small transports
# ----------------

# a step, from a term equal to its first
def psrc(-bk: S.Book, -a: S.Tm, -a2: S.Tm, -b: S.Tm, e: {a == a2 : S.Tm}, p: S.Par<bk, a2, b>) -> S.Par<bk, a, b>:
  %Equal.sym(S.Tm, a, a2, e) : S.Par<bk, _, b>
  p

# a typing, of a term equal to its own
def mu(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -u2: S.Tm, -T0: S.Tm, eu: {u == u2 : S.Tm}, x: S.Typed<bk, g, u2, T0>) -> S.Typed<bk, g, u, T0>:
  %Equal.sym(S.Tm, u, u2, eu) : S.Typed<bk, g, _, T0>
  x

# and at a type equal to its own
def mt(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, -T2: S.Tm, eT: {T0 == T2 : S.Tm}, x: S.Typed<bk, g, u, T2>) -> S.Typed<bk, g, u, T0>:
  %Equal.sym(S.Tm, T0, T2, eT) : S.Typed<bk, g, u, _>
  x

# A step that ends where it starts keeps the typing as it is.
def same(-bk: S.Book, -g: List<&2, S.Tm>, -t: S.Tm, -u: S.Tm, -F0: S.Tm, -T0: S.Tm, et2: {t == F0 : S.Tm}, eu: {u == F0 : S.Tm}, d: S.Typed<bk, g, t, T0>) -> S.Typed<bk, g, u, T0>:
  %Equal.trans(S.Tm, t, F0, u, et2, Equal.sym(S.Tm, u, F0, eu)) : S.Typed<bk, g, _, T0>
  d

# A step of what is put for a body's variable: the two instances convert.
def argp(-bk: S.Book, +f: S.Tm, +x: S.Tm, +y: S.Tm, px: S.Par<bk, x, y>) -> S.Conv<bk, S.inst(f, x), S.inst(f, y)>:
  P.conv(bk, S.inst(f, x), S.inst(f, y), PS.inst(bk, f, f, x, y, P.refl(bk, f), px))

def argc(-bk: S.Book, +f: S.Tm, +x: S.Tm, +y: S.Tm, px: S.Par<bk, x, y>) -> S.Conv<bk, S.inst(f, y), S.inst(f, x)>:
  K.sym(bk, S.inst(f, x), S.inst(f, y), argp(bk, f, x, y, px))

# So of a path, and of a conversion. (The path's first term comes after it,
# with an equation: see Joins.)
def pars.arg(-bk: S.Book, +f: S.Tm, -a: S.Tm, -m: S.Tm, ps: S.Pars<bk, a, m>, +a2: S.Tm, +ea: {a2 == a : S.Tm}) -> S.Pars<bk, S.inst(f, a), S.inst(f, m)>:
  match ps:
    case S.Pars.refl{e}:
      S.Pars.refl{Equal.cong(S.Tm, S.Tm, z => S.inst(f, z), a, m, e)}
    case S.Pars.step{+n, p, rest}:
      S.Pars.step{S.inst(f, n),
        (%ea : S.Par<bk, S.inst(f, _), S.inst(f, n)>; PS.inst(bk, f, f, a2, n, P.refl(bk, f), (%Equal.sym(S.Tm, a2, a, ea) : S.Par<bk, _, n>; p))),
        pars.arg(bk, f, n, m, rest, n, {==})}

def conv.arg(-bk: S.Book, +f: S.Tm, +a: S.Tm, +b: S.Tm, c: S.Conv<bk, a, b>) -> S.Conv<bk, S.inst(f, a), S.inst(f, b)>:
  match c:
    case S.Conv{m, l, r}:
      S.Conv{S.inst(f, m), pars.arg(bk, f, a, m, l, a, {==}), pars.arg(bk, f, b, m, r, b, {==})}

# The book
# --------

def dty(d: S.Def) -> S.Tm:
  match d:
    case S.Def{A, v}:
      A

def dbo(d: S.Def) -> S.Tm:
  match d:
    case S.Def{A, v}:
      v

def und(m: Maybe<&2, S.Def>) -> S.Def:
  match m:
    case None{}:
      S.Def{S.Efq{}, S.Efq{}}
    case Some{x}:
      x

def NoDef(m: Maybe<&2, S.Def>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{x}:
      Empty

def def.nil(-ds: List<&2, S.Def>, -x: S.Def, -j: Nat, e: {ds == [] : List<&2, S.Def>}, at: {List.get(&2, S.Def, ds, j) == Some{x} : Maybe<&2, S.Def>}) -> {None{} == Some{x} : Maybe<&2, S.Def>}:
  %e : {List.get(&2, S.Def, _, j) == Some{x} : Maybe<&2, S.Def>}
  at

def def.hd(-ds: List<&2, S.Def>, -x0: S.Def, -r: List<&2, S.Def>, -x: S.Def, e: {ds == x0 <> r : List<&2, S.Def>}, at: {List.get(&2, S.Def, ds, 0n) == Some{x} : Maybe<&2, S.Def>}) -> {x0 == x : S.Def}:
  Equal.cong(Maybe<&2, S.Def>, S.Def, z => und(z), Some{x0}, Some{x}, (%e : {List.get(&2, S.Def, _, 0n) == Some{x} : Maybe<&2, S.Def>}; at))

def def.tl(-ds: List<&2, S.Def>, -x0: S.Def, -r: List<&2, S.Def>, -x: S.Def, -j: Nat, e: {ds == x0 <> r : List<&2, S.Def>}, at: {List.get(&2, S.Def, ds, 1n+j) == Some{x} : Maybe<&2, S.Def>}) -> {List.get(&2, S.Def, r, j) == Some{x} : Maybe<&2, S.Def>}:
  %e : {List.get(&2, S.Def, _, 1n+j) == Some{x} : Maybe<&2, S.Def>}
  at

def def.mv(-bk: S.Book, -A1: S.Tm, -v1: S.Tm, -A: S.Tm, -v: S.Tm, +e: {S.Def{A1, v1} == S.Def{A, v} : S.Def}, dv: S.Typed<bk, [], v1, A1>) -> S.Typed<bk, [], v, A>:
  %Equal.cong(S.Def, S.Tm, z => dty(z), S.Def{A1, v1}, S.Def{A, v}, e) : S.Typed<bk, [], v, _>
  %Equal.cong(S.Def, S.Tm, z => dbo(z), S.Def{A1, v1}, S.Def{A, v}, e) : S.Typed<bk, [], _, A1>
  dv

# A def of a well typed book has a typed body.
def lookup(-bk: S.Book, -ds: List<&2, S.Def>, w: S.Defs<bk, ds>, k: Nat, -A: S.Tm, -v: S.Tm, at: {List.get(&2, S.Def, ds, k) == Some{S.Def{A, v}} : Maybe<&2, S.Def>}) -> S.Typed<bk, [], v, A>:
  match w k:
    case S.Defs.nil{e} j:
      Empty.absurd(S.Typed<bk, [], v, A>, (%def.nil(ds, S.Def{A, v}, j, e, at) : NoDef(_); Unit{}))
    case S.Defs.con{A1, v1, r, dT, dv, closed, rest, e} 0n:
      def.mv(bk, A1, v1, A, v, def.hd(ds, S.Def{A1, v1}, r, S.Def{A, v}, e, at), dv)
    case S.Defs.con{A1, v1, r, dT, dv, closed, rest, e} 1n+j:
      lookup(bk, r, rest, j, A, v, def.tl(ds, S.Def{A1, v1}, r, S.Def{A, v}, j, e, at))

# Quantities
# ----------

# A lambda that steps to one of a quantity conversion sees as its own
# keeps its liveness, and needs a Data domain no more than it did.
def lam.lv(-p0: S.Q, q: S.Q, r: S.Q, ok: {Bool.or(S.q.eq(r, q), S.q.eq(r, S.q.lin(q))) == True{} : Bool}, lv: {S.q.live(p0) == S.q.live(q) : Bool}) -> {S.q.live(p0) == S.q.live(r) : Bool}:
  match q r:
    case S.Q0{} S.Q0{}:
      lv
    case S.Q0{} S.Q1{}:
      F.no.ft({S.q.live(p0) == True{} : Bool}, ok)
    case S.Q0{} S.Q2{}:
      F.no.ft({S.q.live(p0) == True{} : Bool}, ok)
    case S.Q1{} S.Q0{}:
      F.no.ft({S.q.live(p0) == False{} : Bool}, ok)
    case S.Q1{} S.Q1{}:
      lv
    case S.Q1{} S.Q2{}:
      F.no.ft({S.q.live(p0) == True{} : Bool}, ok)
    case S.Q2{} S.Q0{}:
      F.no.ft({S.q.live(p0) == False{} : Bool}, ok)
    case S.Q2{} S.Q1{}:
      lv
    case S.Q2{} S.Q2{}:
      lv

def lam.dA(-X: Data, q: S.Q, r: S.Q, ok: {Bool.or(S.q.eq(r, q), S.q.eq(r, S.q.lin(q))) == True{} : Bool}, dA: S.When<S.q.eq(q, S.Q2{}), X>) -> S.When<S.q.eq(r, S.Q2{}), X>:
  match q r:
    case S.Q0{} S.Q0{}:
      dA
    case S.Q0{} S.Q1{}:
      F.no.ft(S.When<False{}, X>, ok)
    case S.Q0{} S.Q2{}:
      F.no.ft(S.When<True{}, X>, ok)
    case S.Q1{} S.Q0{}:
      F.no.ft(S.When<False{}, X>, ok)
    case S.Q1{} S.Q1{}:
      dA
    case S.Q1{} S.Q2{}:
      F.no.ft(S.When<True{}, X>, ok)
    case S.Q2{} S.Q0{}:
      F.no.ft(S.When<False{}, X>, ok)
    case S.Q2{} S.Q1{}:
      S.When.not{{==}}
    case S.Q2{} S.Q2{}:
      dA

# The meet of two typed quantities is a typed quantity.
def lab.q(-bk: S.Book, -g: List<&2, S.Tm>, k: Nat, mm: {S.mem(S.QS(), k) == True{} : Bool}) -> S.Typed<bk, g, S.Lab{k}, S.Enu{S.QS()}>:
  S.Typed.lab{k, S.QS(), mm, {==}, {==}}

def qm.go(-bk: S.Book, -g: List<&2, S.Tm>, +c: S.Tm, +d: S.Tm, vc: Q.QV<c>, vd: Q.QV<d>, dc: S.Typed<bk, g, c, S.Enu{S.QS()}>, dd: S.Typed<bk, g, d, S.Enu{S.QS()}>) -> S.Typed<bk, g, S.qmin(c, d), S.Enu{S.QS()}>:
  match vc vd:
    case Q.QV.q2{kc} v:
      %kc : S.Typed<bk, g, S.qmin(_, d), S.Enu{S.QS()}>
      %Q.q2l(d) : S.Typed<bk, g, _, S.Enu{S.QS()}>
      dd
    case Q.QV.q0{kc} v:
      %kc : S.Typed<bk, g, S.qmin(_, d), S.Enu{S.QS()}>
      %Q.q0l(d) : S.Typed<bk, g, _, S.Enu{S.QS()}>
      lab.q(bk, g, 0n, {==})
    case Q.QV.q1{kc} Q.QV.q2{kd}:
      %kc : S.Typed<bk, g, S.qmin(_, d), S.Enu{S.QS()}>
      %kd : S.Typed<bk, g, S.qmin(S.Lab{1n}, _), S.Enu{S.QS()}>
      lab.q(bk, g, 1n, {==})
    case Q.QV.q1{kc} Q.QV.q0{kd}:
      %kc : S.Typed<bk, g, S.qmin(_, d), S.Enu{S.QS()}>
      %kd : S.Typed<bk, g, S.qmin(S.Lab{1n}, _), S.Enu{S.QS()}>
      lab.q(bk, g, 0n, {==})
    case Q.QV.q1{kc} Q.QV.q1{kd}:
      %kc : S.Typed<bk, g, S.qmin(_, d), S.Enu{S.QS()}>
      %kd : S.Typed<bk, g, S.qmin(S.Lab{1n}, _), S.Enu{S.QS()}>
      lab.q(bk, g, 1n, {==})
    case Q.QV.q1{kc} Q.QV.no{nd}:
      %kc : S.Typed<bk, g, S.qmin(_, d), S.Enu{S.QS()}>
      %nd : S.Typed<bk, g, S.qmin.go(Some{S.Q1{}}, _, S.Lab{1n}, d), S.Enu{S.QS()}>
      S.Typed.min{S.Lab{1n}, d, lab.q(bk, g, 1n, {==}), dd, {==}, {==}}
    case Q.QV.no{nc} Q.QV.q2{kd}:
      %kd : S.Typed<bk, g, S.qmin(c, _), S.Enu{S.QS()}>
      %Q.q2r(c) : S.Typed<bk, g, _, S.Enu{S.QS()}>
      dc
    case Q.QV.no{nc} Q.QV.q0{kd}:
      %kd : S.Typed<bk, g, S.qmin(c, _), S.Enu{S.QS()}>
      %Q.q0r(c) : S.Typed<bk, g, _, S.Enu{S.QS()}>
      lab.q(bk, g, 0n, {==})
    case Q.QV.no{nc} Q.QV.q1{kd}:
      %kd : S.Typed<bk, g, S.qmin(c, _), S.Enu{S.QS()}>
      %nc : S.Typed<bk, g, S.qmin.go(_, Some{S.Q1{}}, c, S.Lab{1n}), S.Enu{S.QS()}>
      S.Typed.min{c, S.Lab{1n}, dc, lab.q(bk, g, 1n, {==}), {==}, {==}}
    case Q.QV.no{nc} Q.QV.no{nd}:
      %nc : S.Typed<bk, g, S.qmin.go(_, S.q.of(d), c, d), S.Enu{S.QS()}>
      %nd : S.Typed<bk, g, S.qmin.go(None{}, _, c, d), S.Enu{S.QS()}>
      S.Typed.min{c, d, dc, dd, {==}, {==}}

def qmin.typed(-bk: S.Book, -g: List<&2, S.Tm>, +c: S.Tm, +d: S.Tm, dc: S.Typed<bk, g, c, S.Enu{S.QS()}>, dd: S.Typed<bk, g, d, S.Enu{S.QS()}>) -> S.Typed<bk, g, S.qmin(c, d), S.Enu{S.QS()}>:
  qm.go(bk, g, c, d, Q.qv(c), Q.qv(d), dc, dd)

# The cases that compute
# ----------------------

def at.k(-bk: S.Book, -k: Nat, -k2: Nat, -x: S.Def, ek: {k == k2 : Nat}, at: {List.get(&2, S.Def, bk, k) == Some{x} : Maybe<&2, S.Def>}) -> {List.get(&2, S.Def, bk, k2) == Some{x} : Maybe<&2, S.Def>}:
  %ek : {List.get(&2, S.Def, bk, _) == Some{x} : Maybe<&2, S.Def>}
  at

def def.eq(-bk: S.Book, -k2: Nat, -x: S.Def, -y: S.Def, a1: {List.get(&2, S.Def, bk, k2) == Some{x} : Maybe<&2, S.Def>}, a2: {List.get(&2, S.Def, bk, k2) == Some{y} : Maybe<&2, S.Def>}) -> {x == y : S.Def}:
  Equal.cong(Maybe<&2, S.Def>, S.Def, z => und(z), Some{x}, Some{y}, Equal.trans(Maybe<&2, S.Def>, Some{x}, List.get(&2, S.Def, bk, k2), Some{y}, Equal.sym(Maybe<&2, S.Def>, List.get(&2, S.Def, bk, k2), Some{x}, a1), a2))

# A def's name steps to its body: the body is typed under nothing, so
# under anything, at the def's type under any substitution.
def c.delta(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, -k: Nat, -D0: S.Tm, -v: S.Tm, +s: S.Sb, -k2: Nat, -A2: S.Tm, +v2: S.Tm, at: {List.get(&2, S.Def, bk, k) == Some{S.Def{D0, v}} : Maybe<&2, S.Def>}, at2: {List.get(&2, S.Def, bk, k2) == Some{S.Def{A2, v2}} : Maybe<&2, S.Def>}, ek: {k == k2 : Nat}, closed: {S.shift(v2, 0n, 1n) == v2 : S.Tm}, eu: {u == v2 : S.Tm}, eT: {T0 == S.sub(D0, s) : S.Tm}, dv: S.Typed<bk, [], v2, A2>) -> S.Typed<bk, g, u, T0>:
  %Equal.sym(S.Tm, u, v2, eu) : S.Typed<bk, g, _, T0>
  %Equal.sym(S.Tm, T0, S.sub(D0, s), eT) : S.Typed<bk, g, v2, _>
  %Equal.sym(S.Tm, D0, A2, Equal.cong(S.Def, S.Tm, z => dty(z), S.Def{D0, v}, S.Def{A2, v2}, def.eq(bk, k2, S.Def{D0, v}, S.Def{A2, v2}, at.k(bk, k, k2, S.Def{D0, v}, ek, at), at2))) : S.Typed<bk, g, v2, S.sub(_, s)>
  %I.closed.sub(v2, s, closed) : S.Typed<bk, g, _, S.sub(A2, s)>
  X.closed(bk, v2, A2, dv, g, s)

# An annotation steps inside: its type's step is a conversion.
def c.ann(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +y: S.Tm, +A2: S.Tm, +U2: S.Tm, +pT: S.Par<bk, A2, U2>, eu: {u == S.Ann{y, U2} : S.Tm}, +eA: {T0 == A2 : S.Tm}, ih1: S.Typed<bk, g, U2, S.T1()>, ih2: S.Typed<bk, g, y, T0>) -> S.Typed<bk, g, u, T0>:
  %Equal.sym(S.Tm, T0, A2, eA) : S.Typed<bk, g, u, _>
  S.Typed.conv{U2, S.Typed.ann{y, ih1, S.Typed.conv{A2, (%eA : S.Typed<bk, g, y, _>; ih2), S.Fits.conv{P.conv(bk, A2, U2, pT)}}, eu}, S.Fits.conv{K.sym(bk, A2, U2, P.conv(bk, A2, U2, pT))}}

# An application steps inside: its type names the argument, whose step is
# a conversion.
def c.ap(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +g2: S.Tm, +x: S.Tm, +y: S.Tm, +A: S.Tm, +B0: S.Tm, ihf: S.Typed<bk, g, g2, S.All{q, A, B0}>, ihx: S.Typed<bk, g, y, A>, px: S.Par<bk, x, y>, eu: {u == S.Ap{q, g2, y} : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}) -> S.Typed<bk, g, u, T0>:
  mt(bk, g, u, T0, S.inst(B0, x), eT,
    S.Typed.conv{S.inst(B0, y), S.Typed.ap{q, g2, y, A, B0, ihf, ihx, eu, {==}}, S.Fits.conv{argc(bk, B0, x, y, px)}})

# beta: the lambda's typing says its body is typed under a domain the
# argument's type fits, at a codomain that fits the function type's.
def beta.fin(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, -q: S.Q, +g2: S.Tm, +x: S.Tm, +y: S.Tm, +A: S.Tm, +B0: S.Tm, -p2: S.Q, +A2: S.Tm, +B2: S.Tm, dg: S.Typed<bk, A2 <> g, g2, B2>, ihx: S.Typed<bk, g, y, A>, px: S.Par<bk, x, y>, eu: {u == S.inst(g2, y) : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}, fa: F.Fall(bk, p2, A2, B2, q, A, B0)) -> S.Typed<bk, g, u, T0>:
  (e, (fA, fB)) = fa
  mu(bk, g, u, S.inst(g2, y), T0, eu, mt(bk, g, S.inst(g2, y), T0, S.inst(B0, x), eT,
    S.Typed.conv{S.inst(B2, y), X.inst(bk, g, g2, B2, y, A2, dg, S.Typed.conv{A, ihx, fA}),
      S.Fits.trans{S.inst(B0, y), X.fits.sub(bk, B2, B0, fB, S.Sb{[y], 0n}), S.Fits.conv{argc(bk, B0, x, y, px)}}}))

def beta.go(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, -r: S.Q, +g2: S.Tm, +x: S.Tm, +y: S.Tm, +A: S.Tm, +B0: S.Tm, gl: Gn.GLam<bk, g, r, g2, S.All{q, A, B0}>, ihx: S.Typed<bk, g, y, A>, px: S.Par<bk, x, y>, eu: {u == S.inst(g2, y) : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}) -> S.Typed<bk, g, u, T0>:
  match gl:
    case Gn.GLam{p2, A2, B2, lv, dA, dg, fit}:
      beta.fin(bk, g, u, T0, q, g2, x, y, A, B0, p2, A2, B2, dg, ihx, px, eu, eT, F.fits.all(bk, p2, A2, B2, q, A, B0, fit))

def c.beta(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, -r: S.Q, +g2: S.Tm, +x: S.Tm, +y: S.Tm, +A: S.Tm, +B0: S.Tm, ihf: S.Typed<bk, g, S.Lam{r, g2}, S.All{q, A, B0}>, ihx: S.Typed<bk, g, y, A>, px: S.Par<bk, x, y>, eu: {u == S.inst(g2, y) : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}) -> S.Typed<bk, g, u, T0>:
  beta.go(bk, g, u, T0, q, r, g2, x, y, A, B0, Gn.lam(bk, g, r, g2, S.All{q, A, B0}, ihf), ihx, px, eu, eT)

# split: the match's typing and the pair's give the two applications,
# and the motive at the pair is the motive of the match at its fields.
def split.fin(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +r: S.Q, +g2: S.Tm, +x: S.Tm, +c2: S.Tm, +d2: S.Tm, +B0: S.Tm, -q3: S.Q, -r3: S.Q, +A3: S.Tm, +B3: S.Tm, +P3: S.Tm, +A4: S.Tm, +B4: S.Tm, dg: S.Typed<bk, g, g2, S.All{S.q.fld(r3, q3), A3, S.All{q3, B3, S.sub(P3, S.sb.tup(r3))}}>, dc: S.Typed<bk, g, c2, A4>, dd: S.Typed<bk, g, d2, S.inst(B4, c2)>, pxt: S.Par<bk, x, S.Tup{r, c2, d2}>, eu: {u == S.Ap{q, S.Ap{S.q.fld(r, q), g2, c2}, d2} : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}, eq3: {q3 == q : S.Q}, hP: S.Fits<bk, P3, B0>, cs: {r3 == r : S.Q} & (S.Conv<bk, A4, A3> & S.Conv<bk, B4, B3>)) -> S.Typed<bk, g, u, T0>:
  (er, (cA, cB)) = cs
  mt(bk, g, u, T0, S.inst(B0, x), eT,
    S.Typed.conv{S.inst(P3, S.Tup{r, c2, d2}),
      (%B.split.inst(P3, r, c2, d2) : S.Typed<bk, g, u, _>;
        S.Typed.ap{q, S.Ap{S.q.fld(r, q), g2, c2}, d2, S.inst(B3, c2), S.sub(S.sub(P3, S.sb.tup(r)), S.sb.up(S.Sb{[c2], 0n})),
          S.Typed.ap{S.q.fld(r, q), g2, c2, A3, S.All{q, B3, S.sub(P3, S.sb.tup(r))},
            (%eq3 : S.Typed<bk, g, g2, S.All{S.q.fld(r, _), A3, S.All{_, B3, S.sub(P3, S.sb.tup(r))}}>;
             %er : S.Typed<bk, g, g2, S.All{S.q.fld(_, q3), A3, S.All{q3, B3, S.sub(P3, S.sb.tup(_))}}>;
             dg),
            S.Typed.conv{A4, dc, S.Fits.conv{cA}}, {==}, {==}},
          S.Typed.conv{S.inst(B4, c2), dd, S.Fits.conv{X.conv.sub(bk, B4, B3, cB, S.Sb{[c2], 0n})}},
          eu, {==}}),
      S.Fits.trans{S.inst(B0, S.Tup{r, c2, d2}), X.fits.sub(bk, P3, B0, hP, S.Sb{[S.Tup{r, c2, d2}], 0n}), S.Fits.conv{argc(bk, B0, x, S.Tup{r, c2, d2}, pxt)}}})

def split.mid(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +r: S.Q, +g2: S.Tm, +x: S.Tm, +c2: S.Tm, +d2: S.Tm, +A: S.Tm, +B0: S.Tm, -q3: S.Q, +r3: S.Q, +A3: S.Tm, +B3: S.Tm, +P3: S.Tm, +A4: S.Tm, +B4: S.Tm, dg: S.Typed<bk, g, g2, S.All{S.q.fld(r3, q3), A3, S.All{q3, B3, S.sub(P3, S.sb.tup(r3))}}>, dc: S.Typed<bk, g, c2, A4>, dd: S.Typed<bk, g, d2, S.inst(B4, c2)>, fit4: S.Fits<bk, S.Sig{r, A4, B4}, A>, pxt: S.Par<bk, x, S.Tup{r, c2, d2}>, eu: {u == S.Ap{q, S.Ap{S.q.fld(r, q), g2, c2}, d2} : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}, fa: F.Fall(bk, q3, S.Sig{r3, A3, B3}, P3, q, A, B0)) -> S.Typed<bk, g, u, T0>:
  (eq3, (hS, hP)) = fa
  split.fin(bk, g, u, T0, q, r, g2, x, c2, d2, B0, q3, r3, A3, B3, P3, A4, B4, dg, dc, dd, pxt, eu, eT, eq3, hP,
    F.conv.sig(bk, r, A4, B4, r3, A3, B3, F.fits.sig(bk, S.Sig{r, A4, B4}, S.Sig{r3, A3, B3}, r3, A3, B3, S.Fits.trans{A, fit4, hS}, K.refl(bk, S.Sig{r3, A3, B3}))))

def split.go(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +r: S.Q, +g2: S.Tm, +x: S.Tm, +c2: S.Tm, +d2: S.Tm, +A: S.Tm, +B0: S.Tm, gp: Gn.GPrj<bk, g, g2, S.All{q, A, B0}>, gt: Gn.GTup<bk, g, r, c2, d2, A>, pxt: S.Par<bk, x, S.Tup{r, c2, d2}>, eu: {u == S.Ap{q, S.Ap{S.q.fld(r, q), g2, c2}, d2} : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}) -> S.Typed<bk, g, u, T0>:
  match gp gt:
    case Gn.GPrj{q3, r3, A3, B3, P3, lv, dg, fit} Gn.GTup{A4, B4, dc, dd, fit4}:
      split.mid(bk, g, u, T0, q, r, g2, x, c2, d2, A, B0, q3, r3, A3, B3, P3, A4, B4, dg, dc, dd, fit4, pxt, eu, eT, F.fits.all(bk, q3, S.Sig{r3, A3, B3}, P3, q, A, B0, fit))

def c.split(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +r: S.Q, +g2: S.Tm, +x: S.Tm, +c2: S.Tm, +d2: S.Tm, +A: S.Tm, +B0: S.Tm, ihf: S.Typed<bk, g, S.Prj{g2}, S.All{q, A, B0}>, ihx: S.Typed<bk, g, S.Tup{r, c2, d2}, A>, pxt: S.Par<bk, x, S.Tup{r, c2, d2}>, eu: {u == S.Ap{q, S.Ap{S.q.fld(r, q), g2, c2}, d2} : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}) -> S.Typed<bk, g, u, T0>:
  split.go(bk, g, u, T0, q, r, g2, x, c2, d2, A, B0, Gn.prj(bk, g, g2, S.All{q, A, B0}, ihf), Gn.tup(bk, g, r, c2, d2, A, ihx), pxt, eu, eT)

# hit: the match's typing has its case at the motive of its own label.
def hit.fin(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +k: Nat, -g2: S.Tm, -x: S.Tm, -q: S.Q, -A: S.Tm, -ks: List<&2, Nat>, -q3: S.Q, +P3: S.Tm, +B0: S.Tm, dg: S.Typed<bk, g, g2, S.inst(P3, S.Lab{k})>, ex: {x == S.Lab{k} : S.Tm}, eu: {u == g2 : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}, fa: F.Fall(bk, q3, S.Enu{ks}, P3, q, A, B0)) -> S.Typed<bk, g, u, T0>:
  (e, (hE, hP)) = fa
  mu(bk, g, u, g2, T0, eu, mt(bk, g, g2, T0, S.inst(B0, x), eT,
    (%Equal.sym(S.Tm, x, S.Lab{k}, ex) : S.Typed<bk, g, g2, S.inst(B0, _)>;
     S.Typed.conv{S.inst(P3, S.Lab{k}), dg, X.fits.sub(bk, P3, B0, hP, S.Sb{[S.Lab{k}], 0n})})))

def hit.go(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +k: Nat, -g2: S.Tm, -m: S.Tm, -x: S.Tm, +A: S.Tm, +B0: S.Tm, gm: Gn.GMat<bk, g, k, g2, m, S.All{q, A, B0}>, ex: {x == S.Lab{k} : S.Tm}, eu: {u == g2 : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}) -> S.Typed<bk, g, u, T0>:
  match gm:
    case Gn.GMat{q3, ks, P3, lv, mm, dg, dm, fit}:
      hit.fin(bk, g, u, T0, k, g2, x, q, A, ks, q3, P3, B0, dg, ex, eu, eT, F.fits.all(bk, q3, S.Enu{ks}, P3, q, A, B0, fit))

def c.hit(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +k: Nat, -g2: S.Tm, -m: S.Tm, -x: S.Tm, +A: S.Tm, +B0: S.Tm, ihf: S.Typed<bk, g, S.Mat{k, g2, m}, S.All{q, A, B0}>, ex: {x == S.Lab{k} : S.Tm}, eu: {u == g2 : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}) -> S.Typed<bk, g, u, T0>:
  hit.go(bk, g, u, T0, q, k, g2, m, x, A, B0, Gn.mat(bk, g, k, g2, m, S.All{q, A, B0}, ihf), ex, eu, eT)

# A label typed at a set of labels is one of them (upstream's lab_in).
def lin.at(+bk: S.Book, +j: Nat, +ks: List<&2, Nat>, +js: List<&2, Nat>, -Y: S.Tm, mm: {S.mem(js, j) == True{} : Bool}, cy: S.Conv<bk, S.Enu{js}, Y>, a: F.At<bk, Y, S.Enu{ks}>) -> {S.mem(ks, j) == True{} : Bool}:
  match a:
    case F.At.refl{e}:
      %Equal.sym(List<&2, Nat>, ks, js, F.conv.enu(bk, js, ks, (%e : S.Conv<bk, S.Enu{js}, _>; cy))) : {S.mem(_, j) == True{} : Bool}
      mm
    case F.At.typ{f, tY, tX}:
      Empty.absurd({S.mem(ks, j) == True{} : Bool}, K.ne(12n, 4n, tX, {==}))
    case F.At.enu{+ks1, +js1, w1, eY, eX}:
      %Equal.cong(S.Tm, List<&2, Nat>, z => F.ce(z), S.Enu{js1}, S.Enu{ks}, Equal.sym(S.Tm, S.Enu{ks}, S.Enu{js1}, eX)) : {S.mem(_, j) == True{} : Bool}
      F.mem.in(ks1, js1, j, w1)((%Equal.sym(List<&2, Nat>, ks1, js, F.conv.enu(bk, js, ks1, (%eY : S.Conv<bk, S.Enu{js}, _>; cy))) : {S.mem(_, j) == True{} : Bool}; mm))
    case F.At.all{q1, A1, B1, C1, D1, dom, cod, eY, eX}:
      Empty.absurd({S.mem(ks, j) == True{} : Bool}, (%eX : T.At(12n, _); Unit{}))

def lin.r(+bk: S.Book, +j: Nat, +ks: List<&2, Nat>, +js: List<&2, Nat>, mm: {S.mem(js, j) == True{} : Bool}, r: F.AtR<bk, S.Enu{js}, S.Enu{ks}>) -> {S.mem(ks, j) == True{} : Bool}:
  match r:
    case F.AtR{Y, cy, a}:
      lin.at(bk, j, ks, js, Y, mm, cy, a)

def lin.go(+bk: S.Book, +j: Nat, +ks: List<&2, Nat>, gl: Gn.GLab<bk, j, S.Enu{ks}>) -> {S.mem(ks, j) == True{} : Bool}:
  match gl:
    case Gn.GLab{+js, mm, fit}:
      lin.r(bk, j, ks, js, mm, F.fits.at(bk, S.Enu{js}, S.Enu{ks}, fit, S.Enu{ks}, K.refl(bk, S.Enu{ks}), {==}))

def lab.in(+bk: S.Book, -g: List<&2, S.Tm>, +j: Nat, +ks: List<&2, Nat>, d: S.Typed<bk, g, S.Lab{j}, S.Enu{ks}>) -> {S.mem(ks, j) == True{} : Bool}:
  lin.go(bk, j, ks, Gn.lab(bk, g, j, S.Enu{ks}, d))

# miss: the match's typing has its other case at the labels but its own,
# and the argument is one of those.
def miss.fin(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +j: Nat, +k: Nat, +n2: S.Tm, -x: S.Tm, +A: S.Tm, +B0: S.Tm, -q3: S.Q, +ks: List<&2, Nat>, +P3: S.Tm, dn: S.Typed<bk, g, n2, S.All{q3, S.Enu{S.del(ks, k)}, P3}>, dxl: S.Typed<bk, g, S.Lab{j}, A>, +ne: {Nat.is_eq(j, k) == False{} : Bool}, ex: {x == S.Lab{j} : S.Tm}, eu: {u == S.Ap{q, n2, S.Lab{j}} : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}, fa: F.Fall(bk, q3, S.Enu{ks}, P3, q, A, B0)) -> S.Typed<bk, g, u, T0>:
  (eq3, (hE, hP)) = fa
  mt(bk, g, u, T0, S.inst(B0, x), eT,
    (%Equal.sym(S.Tm, x, S.Lab{j}, ex) : S.Typed<bk, g, u, S.inst(B0, _)>;
     S.Typed.conv{S.inst(P3, S.Lab{j}),
       S.Typed.ap{q, n2, S.Lab{j}, S.Enu{S.del(ks, k)}, P3,
         (%eq3 : S.Typed<bk, g, n2, S.All{_, S.Enu{S.del(ks, k)}, P3}>; dn),
         S.Typed.lab{j, S.del(ks, k), F.mem.del(ks, k, j, ne)(lab.in(bk, g, j, ks, S.Typed.conv{A, dxl, hE})), {==}, {==}},
         eu, {==}},
       X.fits.sub(bk, P3, B0, hP, S.Sb{[S.Lab{j}], 0n})}))

def miss.go(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +j: Nat, +k: Nat, -h: S.Tm, +n2: S.Tm, -x: S.Tm, +A: S.Tm, +B0: S.Tm, gm: Gn.GMat<bk, g, k, h, n2, S.All{q, A, B0}>, dxl: S.Typed<bk, g, S.Lab{j}, A>, +ne: {Nat.is_eq(j, k) == False{} : Bool}, ex: {x == S.Lab{j} : S.Tm}, eu: {u == S.Ap{q, n2, S.Lab{j}} : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}) -> S.Typed<bk, g, u, T0>:
  match gm:
    case Gn.GMat{q3, ks, P3, lv, mm, dh, dn, fit}:
      miss.fin(bk, g, u, T0, q, j, k, n2, x, A, B0, q3, ks, P3, dn, dxl, ne, ex, eu, eT, F.fits.all(bk, q3, S.Enu{ks}, P3, q, A, B0, fit))

def c.miss(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +j: Nat, +k: Nat, -h: S.Tm, +n2: S.Tm, -x: S.Tm, +A: S.Tm, +B0: S.Tm, ihf: S.Typed<bk, g, S.Mat{k, h, n2}, S.All{q, A, B0}>, dxl: S.Typed<bk, g, S.Lab{j}, A>, +ne: {Nat.is_eq(j, k) == False{} : Bool}, ex: {x == S.Lab{j} : S.Tm}, eu: {u == S.Ap{q, n2, S.Lab{j}} : S.Tm}, eT: {T0 == S.inst(B0, x) : S.Tm}) -> S.Typed<bk, g, u, T0>:
  miss.go(bk, g, u, T0, q, j, k, h, n2, x, A, B0, Gn.mat(bk, g, k, h, n2, S.All{q, A, B0}, ihf), dxl, ne, ex, eu, eT)

# A pair steps inside: its second field's type names the first.
def c.tup(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +q: S.Q, +a: S.Tm, +c2: S.Tm, +d2: S.Tm, +A: S.Tm, +B0: S.Tm, iha: S.Typed<bk, g, c2, A>, ihb: S.Typed<bk, g, d2, S.inst(B0, a)>, pa: S.Par<bk, a, c2>, eu: {u == S.Tup{q, c2, d2} : S.Tm}, eT: {T0 == S.Sig{q, A, B0} : S.Tm}) -> S.Typed<bk, g, u, T0>:
  S.Typed.tup{q, c2, d2, A, B0, iha, S.Typed.conv{S.inst(B0, a), ihb, S.Fits.conv{argp(bk, B0, a, c2, pa)}}, eu, eT}

# An equality type steps inside: its sides are at the type's step.
def c.eql(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +c2: S.Tm, +d2: S.Tm, +A: S.Tm, +U2: S.Tm, ihA: S.Typed<bk, g, U2, S.T1()>, iha: S.Typed<bk, g, c2, A>, ihb: S.Typed<bk, g, d2, A>, +pT: S.Par<bk, A, U2>, eu: {u == S.Eql{c2, d2, U2} : S.Tm}, eT: {T0 == S.T2() : S.Tm}) -> S.Typed<bk, g, u, T0>:
  S.Typed.eql{c2, d2, U2, ihA, S.Typed.conv{A, iha, S.Fits.conv{P.conv(bk, A, U2, pT)}}, S.Typed.conv{A, ihb, S.Fits.conv{P.conv(bk, A, U2, pT)}}, eu, eT}

# A rewrite steps inside: the motive's step and the proof's are
# conversions of the motive at each end.
def c.rwt(-bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +e: S.Tm, +P0: S.Tm, +a: S.Tm, +b: S.Tm, +A: S.Tm, +d2: S.Tm, +R2: S.Tm, +g2: S.Tm, pe: S.Par<bk, e, d2>, +pP: S.Par<bk, P0, R2>, ihe: S.Typed<bk, g, d2, S.Eql{a, b, A}>, ihP: S.Typed<bk, S.Eql{S.shift(a, 0n, 1n), S.Var{0n}, S.shift(A, 0n, 1n)} <> A <> g, R2, S.T1()>, ihf: S.Typed<bk, g, g2, S.inst(S.inst(P0, S.Rfl{}), a)>, fit: S.Fits<bk, S.inst(S.inst(P0, S.shift(e, 0n, 1n)), b), T0>, eu: {u == S.Rwt{d2, R2, g2} : S.Tm}) -> S.Typed<bk, g, u, T0>:
  S.Typed.rwt{d2, R2, g2, a, b, A, ihe, ihP,
    S.Fits.trans{S.inst(S.inst(P0, S.shift(e, 0n, 1n)), b),
      S.Fits.conv{K.sym(bk, S.inst(S.inst(P0, S.shift(e, 0n, 1n)), b), S.inst(S.inst(R2, S.shift(d2, 0n, 1n)), b),
        P.conv(bk, S.inst(S.inst(P0, S.shift(e, 0n, 1n)), b), S.inst(S.inst(R2, S.shift(d2, 0n, 1n)), b),
          PS.inst(bk, S.inst(P0, S.shift(e, 0n, 1n)), S.inst(R2, S.shift(d2, 0n, 1n)), b, b, PS.inst(bk, P0, R2, S.shift(e, 0n, 1n), S.shift(d2, 0n, 1n), pP, PS.ps(bk, e, d2, pe, 0n)), P.refl(bk, b))))},
      fit},
    S.Typed.conv{S.inst(S.inst(P0, S.Rfl{}), a), ihf,
      S.Fits.conv{P.conv(bk, S.inst(S.inst(P0, S.Rfl{}), a), S.inst(S.inst(R2, S.Rfl{}), a),
        PS.inst(bk, S.inst(P0, S.Rfl{}), S.inst(R2, S.Rfl{}), a, a, PS.inst(bk, P0, R2, S.Rfl{}, S.Rfl{}, pP, P.refl(bk, S.Rfl{})), P.refl(bk, a)))}},
    eu}

# cast: {==} at an equality type has sides that convert (Equal), so the
# motive at one converts with the motive at the other.
def c.cast(+bk: S.Book, -g: List<&2, S.Tm>, -u: S.Tm, -T0: S.Tm, +P0: S.Tm, +a: S.Tm, +b: S.Tm, +A: S.Tm, -g2: S.Tm, de: S.Typed<bk, g, S.Rfl{}, S.Eql{a, b, A}>, ihf: S.Typed<bk, g, g2, S.inst(S.inst(P0, S.Rfl{}), a)>, fit: S.Fits<bk, S.inst(S.inst(P0, S.Rfl{}), b), T0>, eu: {u == g2 : S.Tm}) -> S.Typed<bk, g, u, T0>:
  mu(bk, g, u, g2, T0, eu,
    S.Typed.conv{S.inst(S.inst(P0, S.Rfl{}), a), ihf,
      S.Fits.trans{S.inst(S.inst(P0, S.Rfl{}), b),
        S.Fits.conv{conv.arg(bk, S.inst(P0, S.Rfl{}), a, b, Eq.rfl.conv(bk, g, S.Eql{a, b, A}, a, b, A, de, K.refl(bk, S.Eql{a, b, A})))},
        fit}})

# Computing keeps the type
# ------------------------

def sr(+bk: S.Book, +w: S.WellTyped(bk), -g: List<&2, S.Tm>, -t: S.Tm, -u: S.Tm, -T0: S.Tm, +d: S.Typed<bk, g, t, T0>, +p: S.Par<bk, t, u>) -> S.Typed<bk, g, u, T0>:
  match d:
    case S.Typed.var{i, A, at, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          same(bk, g, t, u, S.Var{i2}, T0, et2, eu, d)
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Var{i}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Var{i}, et), et2) : T.At(0n, _); Unit{}))
    case S.Typed.ref{k, D0, v, s, at, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          same(bk, g, t, u, S.Ref{k2}, T0, et2, eu, d)
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          c.delta(bk, g, u, T0, k, D0, v, s, k2, A2, v2, at, at2, Equal.cong(S.Tm, Nat, z => T.cn(z), S.Ref{k}, S.Ref{k2}, Equal.trans(S.Tm, S.Ref{k}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2)), closed, eu, eT, lookup(bk, bk, w, k2, A2, v2, at2))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ref{k}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Ref{k}, et), et2) : T.At(1n, _); Unit{}))
    case S.Typed.ann{x, dT, dx, et}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          c.ann(bk, g, u, T0, y, A2, U2, pT, eu, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ann{x, T0}, S.Ann{x2, A2}, Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2)), sr(bk, w, g, T0, U2, S.T1(), dT, psrc(bk, T0, A2, U2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ann{x, T0}, S.Ann{x2, A2}, Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2)), pT)), sr(bk, w, g, x, y, T0, dx, psrc(bk, x, x2, y, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Ann{x, T0}, S.Ann{x2, A2}, Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2)), px)))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          mu(bk, g, u, y, T0, eu, sr(bk, w, g, x, y, T0, dx, psrc(bk, x, x2, y, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Ann{x, T0}, S.Ann{x2, A2}, Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2)), px)))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ann{x, T0}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Ann{x, T0}, et), et2) : T.At(2n, _); Unit{}))
    case S.Typed.let{q, v, f, V, dv, dV, df, et}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          S.Typed.let{q2, w2, g2, V, sr(bk, w, g, v, w2, V, dv, psrc(bk, v, v2, w2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Let{q, v, f}, S.Let{q2, v2, f2}, Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2)), pv)), (%Equal.cong(S.Tm, S.Q, z => T.cq(z), S.Let{q, v, f}, S.Let{q2, v2, f2}, Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2)) : S.When<S.q.eq(_, S.Q2{}), S.Typed<bk, g, V, S.T2()>>; dV), sr(bk, w, g, S.inst(f, v), S.inst(g2, w2), T0, df, psrc(bk, S.inst(f, v), S.inst(f2, v2), S.inst(g2, w2), Equal.cong(S.Tm, S.Tm, z => S.inst(T.c2(z), T.c1(z)), S.Let{q, v, f}, S.Let{q2, v2, f2}, Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2)), PS.inst(bk, f2, g2, v2, w2, pf, pv))), eu}
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          mu(bk, g, u, S.inst(g2, w2), T0, eu, sr(bk, w, g, S.inst(f, v), S.inst(g2, w2), T0, df, psrc(bk, S.inst(f, v), S.inst(f2, v2), S.inst(g2, w2), Equal.cong(S.Tm, S.Tm, z => S.inst(T.c2(z), T.c1(z)), S.Let{q, v, f}, S.Let{q2, v2, f2}, Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2)), PS.inst(bk, f2, g2, v2, w2, pf, pv))))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Let{q, v, f}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et), et2) : T.At(3n, _); Unit{}))
    case S.Typed.typ{q, dq, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          S.Typed.typ{r2, sr(bk, w, g, q, r2, S.Enu{S.QS()}, dq, psrc(bk, q, q2, r2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Typ{q}, S.Typ{q2}, Equal.trans(S.Tm, S.Typ{q}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2)), pq)), eu, eT}
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Typ{q}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Typ{q}, et), et2) : T.At(4n, _); Unit{}))
    case S.Typed.min{a, b, da, db, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          S.Typed.min{c2, d2, sr(bk, w, g, a, c2, S.Enu{S.QS()}, da, psrc(bk, a, a2, c2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Min{a, b}, S.Min{a2, b2}, Equal.trans(S.Tm, S.Min{a, b}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2)), pa)), sr(bk, w, g, b, d2, S.Enu{S.QS()}, db, psrc(bk, b, b2, d2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Min{a, b}, S.Min{a2, b2}, Equal.trans(S.Tm, S.Min{a, b}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2)), pb)), eu, eT}
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Min{a, b}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2) : T.At(5n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          mu(bk, g, u, S.qmin(c2, d2), T0, eu, mt(bk, g, S.qmin(c2, d2), T0, S.Enu{S.QS()}, eT, qmin.typed(bk, g, c2, d2, sr(bk, w, g, a, c2, S.Enu{S.QS()}, da, psrc(bk, a, a2, c2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Min{a, b}, S.Min{a2, b2}, Equal.trans(S.Tm, S.Min{a, b}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2)), pa)), sr(bk, w, g, b, d2, S.Enu{S.QS()}, db, psrc(bk, b, b2, d2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Min{a, b}, S.Min{a2, b2}, Equal.trans(S.Tm, S.Min{a, b}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Min{a, b}, et), et2)), pb)))))
    case S.Typed.all{q, A, B, dA, dB, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          S.Typed.all{q, C2, D2, sr(bk, w, g, A, C2, S.kindof(q, S.T1()), dA, psrc(bk, A, A2, C2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.All{q, A, B}, S.All{q2, A2, B2}, Equal.trans(S.Tm, S.All{q, A, B}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2)), pA)), X.ctx(bk, g, D2, S.T1(), A, C2, sr(bk, w, A <> g, B, D2, S.T1(), dB, psrc(bk, B, B2, D2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.All{q, A, B}, S.All{q2, A2, B2}, Equal.trans(S.Tm, S.All{q, A, B}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2)), pB)), K.sym(bk, A, C2, P.conv(bk, A, C2, psrc(bk, A, A2, C2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.All{q, A, B}, S.All{q2, A2, B2}, Equal.trans(S.Tm, S.All{q, A, B}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2)), pA)))), (%Equal.sym(S.Q, q, q2, Equal.cong(S.Tm, S.Q, z => T.cq(z), S.All{q, A, B}, S.All{q2, A2, B2}, Equal.trans(S.Tm, S.All{q, A, B}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2))) : {u == S.All{_, C2, D2} : S.Tm}; eu), eT}
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Efq{}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.All{q, A, B}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.All{q, A, B}, et), et2) : T.At(6n, _); Unit{}))
    case S.Typed.lam{p0, q, A, B, f, lv, dA, df, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          S.Typed.lam{p0, r2, A, B, g2, lam.lv(p0, q, r2, (%Equal.sym(S.Q, q, q2, Equal.cong(S.Tm, S.Q, z => T.cq(z), S.Lam{q, f}, S.Lam{q2, f2}, Equal.trans(S.Tm, S.Lam{q, f}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2))) : {Bool.or(S.q.eq(r2, _), S.q.eq(r2, S.q.lin(_))) == True{} : Bool}; ok), lv), lam.dA(S.Typed<bk, g, A, S.T2()>, q, r2, (%Equal.sym(S.Q, q, q2, Equal.cong(S.Tm, S.Q, z => T.cq(z), S.Lam{q, f}, S.Lam{q2, f2}, Equal.trans(S.Tm, S.Lam{q, f}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2))) : {Bool.or(S.q.eq(r2, _), S.q.eq(r2, S.q.lin(_))) == True{} : Bool}; ok), dA), sr(bk, w, A <> g, f, g2, B, df, psrc(bk, f, f2, g2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Lam{q, f}, S.Lam{q2, f2}, Equal.trans(S.Tm, S.Lam{q, f}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2)), pf)), eu, eT}
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lam{q, f}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Lam{q, f}, et), et2) : T.At(7n, _); Unit{}))
    case S.Typed.ap{q, f, x, A, B, df, dx, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          c.ap(bk, g, u, T0, q, g2, x, y2, A, B, sr(bk, w, g, f, g2, S.All{q, A, B}, df, psrc(bk, f, f2, g2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Ap{q, f, x}, S.Ap{q2, f2, x2}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), pf)), sr(bk, w, g, x, y2, A, dx, psrc(bk, x, x2, y2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ap{q, f, x}, S.Ap{q2, f2, x2}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), px)), psrc(bk, x, x2, y2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ap{q, f, x}, S.Ap{q2, f2, x2}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), px), (%Equal.sym(S.Q, q, q2, Equal.cong(S.Tm, S.Q, z => T.cq(z), S.Ap{q, f, x}, S.Ap{q2, f2, x2}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2))) : {u == S.Ap{_, g2, y2} : S.Tm}; eu), eT)
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          c.beta(bk, g, u, T0, q, r2, g2, x, y2, A, B, sr(bk, w, g, f, S.Lam{r2, g2}, S.All{q, A, B}, df, S.Par.lam{r2, r2, f2, g2, pf, P.q.refl(r2), Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Ap{q, f, x}, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), {==}}), sr(bk, w, g, x, y2, A, dx, psrc(bk, x, x2, y2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ap{q, f, x}, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), px)), psrc(bk, x, x2, y2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ap{q, f, x}, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), px), eu, eT)
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          c.split(bk, g, u, T0, q, r2, g2, x, c2, d2, A, B, sr(bk, w, g, f, S.Prj{g2}, S.All{q, A, B}, df, S.Par.prj{h2, g2, ph, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Ap{q, f, x}, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), {==}}), sr(bk, w, g, x, S.Tup{r2, c2, d2}, A, dx, S.Par.tup{r2, a2, c2, b2, d2, pa, pb, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ap{q, f, x}, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), {==}}), S.Par.tup{r2, a2, c2, b2, d2, pa, pb, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ap{q, f, x}, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), {==}}, (%Equal.sym(S.Q, q, q2, Equal.cong(S.Tm, S.Q, z => T.cq(z), S.Ap{q, f, x}, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2))) : {u == S.Ap{_, S.Ap{S.q.fld(r2, _), g2, c2}, d2} : S.Tm}; eu), eT)
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          c.hit(bk, g, u, T0, q, k2, g2, m2, x, A, B, sr(bk, w, g, f, S.Mat{k2, g2, m2}, S.All{q, A, B}, df, S.Par.mat{k2, h2, g2, m2, m2, ph, P.refl(bk, m2), Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Ap{q, f, x}, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), {==}}), Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ap{q, f, x}, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), eu, eT)
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          c.miss(bk, g, u, T0, q, j2, k2, h2, n2, x, A, B, sr(bk, w, g, f, S.Mat{k2, h2, n2}, S.All{q, A, B}, df, S.Par.mat{k2, h2, h2, m2, n2, P.refl(bk, h2), pn, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Ap{q, f, x}, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), {==}}), (%Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ap{q, f, x}, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)) : S.Typed<bk, g, _, A>; dx), ne, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Ap{q, f, x}, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2)), (%Equal.sym(S.Q, q, q2, Equal.cong(S.Tm, S.Q, z => T.cq(z), S.Ap{q, f, x}, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2))) : {u == S.Ap{_, n2, S.Lab{j2}} : S.Tm}; eu), eT)
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Ap{q, f, x}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et), et2) : T.At(8n, _); Unit{}))
    case S.Typed.sig{q, A, B, k, dA, dB, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          S.Typed.sig{q, C2, D2, k, sr(bk, w, g, A, C2, S.kindof(q, S.Typ{k}), dA, psrc(bk, A, A2, C2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Sig{q, A, B}, S.Sig{q2, A2, B2}, Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2)), pA)), X.ctx(bk, g, D2, S.Typ{S.shift(k, 0n, 1n)}, A, C2, sr(bk, w, A <> g, B, D2, S.Typ{S.shift(k, 0n, 1n)}, dB, psrc(bk, B, B2, D2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Sig{q, A, B}, S.Sig{q2, A2, B2}, Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2)), pB)), K.sym(bk, A, C2, P.conv(bk, A, C2, psrc(bk, A, A2, C2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Sig{q, A, B}, S.Sig{q2, A2, B2}, Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2)), pA)))), (%Equal.sym(S.Q, q, q2, Equal.cong(S.Tm, S.Q, z => T.cq(z), S.Sig{q, A, B}, S.Sig{q2, A2, B2}, Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2))) : {u == S.Sig{_, C2, D2} : S.Tm}; eu), eT}
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Sig{q, A, B}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et), et2) : T.At(9n, _); Unit{}))
    case S.Typed.tup{q, a, b, A, B, da, db, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          c.tup(bk, g, u, T0, q, a, c2, d2, A, B, sr(bk, w, g, a, c2, A, da, psrc(bk, a, a2, c2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Tup{q, a, b}, S.Tup{q2, a2, b2}, Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2)), pa)), sr(bk, w, g, b, d2, S.inst(B, a), db, psrc(bk, b, b2, d2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Tup{q, a, b}, S.Tup{q2, a2, b2}, Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2)), pb)), psrc(bk, a, a2, c2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Tup{q, a, b}, S.Tup{q2, a2, b2}, Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2)), pa), (%Equal.sym(S.Q, q, q2, Equal.cong(S.Tm, S.Q, z => T.cq(z), S.Tup{q, a, b}, S.Tup{q2, a2, b2}, Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2))) : {u == S.Tup{_, c2, d2} : S.Tm}; eu), eT)
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Tup{q, a, b}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et), et2) : T.At(10n, _); Unit{}))
    case S.Typed.prj{q, r, h, A, B, P0, lv, dh, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          S.Typed.prj{q, r, g2, A, B, P0, lv, sr(bk, w, g, h, g2, S.All{S.q.fld(r, q), A, S.All{q, B, S.sub(P0, S.sb.tup(r))}}, dh, psrc(bk, h, h2, g2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Prj{h}, S.Prj{h2}, Equal.trans(S.Tm, S.Prj{h}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2)), ph)), eu, eT}
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Prj{h}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Prj{h}, et), et2) : T.At(11n, _); Unit{}))
    case S.Typed.enu{ks, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          same(bk, g, t, u, S.Enu{ks2}, T0, et2, eu, d)
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Enu{ks}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Enu{ks}, et), et2) : T.At(12n, _); Unit{}))
    case S.Typed.lab{k, ks, mm, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          same(bk, g, t, u, S.Lab{k2}, T0, et2, eu, d)
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Lab{k}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Lab{k}, et), et2) : T.At(13n, _); Unit{}))
    case S.Typed.mat{q, k, ks, h, m, P0, lv, mm, dh, dm, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          S.Typed.mat{q, k, ks, g2, n2, P0, lv, mm, sr(bk, w, g, h, g2, S.inst(P0, S.Lab{k}), dh, psrc(bk, h, h2, g2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Mat{k, h, m}, S.Mat{k2, h2, m2}, Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2)), ph)), sr(bk, w, g, m, n2, S.All{q, S.Enu{S.del(ks, k)}, P0}, dm, psrc(bk, m, m2, n2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Mat{k, h, m}, S.Mat{k2, h2, m2}, Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2)), pn)), (%Equal.sym(Nat, k, k2, Equal.cong(S.Tm, Nat, z => T.cn(z), S.Mat{k, h, m}, S.Mat{k2, h2, m2}, Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2))) : {u == S.Mat{_, g2, n2} : S.Tm}; eu), eT}
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Mat{k, h, m}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et), et2) : T.At(14n, _); Unit{}))
    case S.Typed.efq{q, P0, lv, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          same(bk, g, t, u, S.Efq{}, T0, et2, eu, d)
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Efq{}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Efq{}, et), et2) : T.At(15n, _); Unit{}))
    case S.Typed.eql{a, b, A, dA, da, db, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          c.eql(bk, g, u, T0, c2, d2, A, U2, sr(bk, w, g, A, U2, S.T1(), dA, psrc(bk, A, A2, U2, Equal.cong(S.Tm, S.Tm, z => T.c3(z), S.Eql{a, b, A}, S.Eql{a2, b2, A2}, Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2)), pT)), sr(bk, w, g, a, c2, A, da, psrc(bk, a, a2, c2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Eql{a, b, A}, S.Eql{a2, b2, A2}, Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2)), pa)), sr(bk, w, g, b, d2, A, db, psrc(bk, b, b2, d2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Eql{a, b, A}, S.Eql{a2, b2, A2}, Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2)), pb)), psrc(bk, A, A2, U2, Equal.cong(S.Tm, S.Tm, z => T.c3(z), S.Eql{a, b, A}, S.Eql{a2, b2, A2}, Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2)), pT), eu, eT)
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Eql{a, b, A}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et), et2) : T.At(16n, _); Unit{}))
    case S.Typed.rfl{a, b, A, c, et, eT}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          same(bk, g, t, u, S.Rfl{}, T0, et2, eu, d)
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rfl{}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Rfl{}, et), et2) : T.At(17n, _); Unit{}))
    case S.Typed.rwt{e, P0, f, a, b, A, de, dP, fit, df, et}:
      match p:
        case S.Par.var{i2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Var{i2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.ref{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.ann{x2, y, A2, U2, px, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.let{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.typ{q2, r2, pq, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Typ{q2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.min{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.all{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.All{q2, A2, B2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.lam{q2, r2, f2, g2, pf, ok, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Lam{q2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.ap{q2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Ap{q2, f2, x2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.sig{q2, A2, C2, B2, D2, pA, pB, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Sig{q2, A2, B2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.tup{q2, a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Tup{q2, a2, b2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.prj{h2, g2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Prj{h2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.enu{ks2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Enu{ks2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.lab{k2, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Lab{k2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.mat{k2, h2, g2, m2, n2, ph, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Mat{k2, h2, m2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.efq{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Efq{}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.eql{a2, c2, b2, d2, A2, U2, pa, pb, pT, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Eql{a2, b2, A2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.rfl{et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Rfl{}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.rwt{e2, d2, P2, R2, f2, g2, pe, pP, pf, et2, eu}:
          c.rwt(bk, g, u, T0, e, P0, a, b, A, d2, R2, g2, psrc(bk, e, e2, d2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Rwt{e, P0, f}, S.Rwt{e2, P2, f2}, Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2)), pe), psrc(bk, P0, P2, R2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Rwt{e, P0, f}, S.Rwt{e2, P2, f2}, Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2)), pP), sr(bk, w, g, e, d2, S.Eql{a, b, A}, de, psrc(bk, e, e2, d2, Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Rwt{e, P0, f}, S.Rwt{e2, P2, f2}, Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2)), pe)), sr(bk, w, S.Eql{S.shift(a, 0n, 1n), S.Var{0n}, S.shift(A, 0n, 1n)} <> A <> g, P0, R2, S.T1(), dP, psrc(bk, P0, P2, R2, Equal.cong(S.Tm, S.Tm, z => T.c2(z), S.Rwt{e, P0, f}, S.Rwt{e2, P2, f2}, Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2)), pP)), sr(bk, w, g, f, g2, S.inst(S.inst(P0, S.Rfl{}), a), df, psrc(bk, f, f2, g2, Equal.cong(S.Tm, S.Tm, z => T.c3(z), S.Rwt{e, P0, f}, S.Rwt{e2, P2, f2}, Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Rwt{e2, P2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2)), pf)), fit, eu)
        case S.Par.delta{k2, A2, v2, at2, closed, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Ref{k2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.unann{x2, y, A2, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Ann{x2, A2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.unlet{q2, v2, w2, f2, g2, pv, pf, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Let{q2, v2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.beta{q2, r2, f2, g2, x2, y2, pf, px, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Ap{q2, S.Lam{r2, f2}, x2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.split{q2, r2, h2, g2, a2, c2, b2, d2, ph, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Ap{q2, S.Prj{h2}, S.Tup{r2, a2, b2}}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.hit{q2, k2, h2, g2, m2, ph, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{k2}}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.miss{q2, j2, k2, h2, m2, n2, ne, pn, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Ap{q2, S.Mat{k2, h2, m2}, S.Lab{j2}}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
        case S.Par.cast{P2, f2, g2, pf, et2, eu}:
          c.cast(bk, g, u, T0, P0, a, b, A, g2, (%Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Rwt{e, P0, f}, S.Rwt{S.Rfl{}, P2, f2}, Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2)) : S.Typed<bk, g, _, S.Eql{a, b, A}>; de), sr(bk, w, g, f, g2, S.inst(S.inst(P0, S.Rfl{}), a), df, psrc(bk, f, f2, g2, Equal.cong(S.Tm, S.Tm, z => T.c3(z), S.Rwt{e, P0, f}, S.Rwt{S.Rfl{}, P2, f2}, Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2)), pf)), (%Equal.cong(S.Tm, S.Tm, z => T.c1(z), S.Rwt{e, P0, f}, S.Rwt{S.Rfl{}, P2, f2}, Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Rwt{S.Rfl{}, P2, f2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2)) : S.Fits<bk, S.inst(S.inst(P0, S.shift(_, 0n, 1n)), b), T0>; fit), eu)
        case S.Par.meet{a2, c2, b2, d2, pa, pb, et2, eu}:
          Empty.absurd(S.Typed<bk, g, u, T0>, (%Equal.trans(S.Tm, S.Rwt{e, P0, f}, t, S.Min{a2, b2}, Equal.sym(S.Tm, t, S.Rwt{e, P0, f}, et), et2) : T.At(18n, _); Unit{}))
    case S.Typed.conv{U0, d2, fit}:
      S.Typed.conv{U0, sr(bk, w, g, t, u, U0, d2, p), fit}

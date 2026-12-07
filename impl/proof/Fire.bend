import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Closed.bend as Cl
import ./Conv.bend as K
import ./Fit.bend as F
import ./Gen.bend as Gn
import ./Gen2.bend as G2
import ./Canon.bend as C
import ./Data.bend as Dt
import ./KEq.bend as E

# What a closed, typed function asks of its argument (upstream's fire_ok):
# a lambda's argument runs as the lambda's variable does, and is data
# where the lambda is +; a pair match's is live, and a pair where it is a
# value; a label match's is live, and a label; and the match on no label
# has no argument that is a value. Each is the function's typing, read by
# generation, with what fits a function type (Fit.fits.all) and the form
# of a value's type (Canon.vform).

# Small facts
# -----------

def same.of(a: Bool, b: Bool, e: {a == b : Bool}) -> {S.same(b, a) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      E.no({S.same(False{}, True{}) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case False{} True{}:
      E.no({S.same(True{}, False{}) == True{} : Bool}, e)
    case False{} False{}:
      {==}

# where q runs, what holds if q runs holds
def or.live(lq: Bool, -b: Bool, el: {lq == True{} : Bool}, e: {Bool.or(Bool.not(lq), b) == True{} : Bool}) -> {b == True{} : Bool}:
  match lq:
    case True{}:
      e
    case False{}:
      E.no({b == True{} : Bool}, el)

# the two halves of what fits a function type
def fall.q(-bk: S.Book, -p: S.Q, -A: S.Tm, -B: S.Tm, -q: S.Q, -C0: S.Tm, -D: S.Tm, fa: F.Fall(bk, p, A, B, q, C0, D)) -> {p == q : S.Q}:
  (e, r) = fa
  e

def fall.d(-bk: S.Book, -p: S.Q, -A: S.Tm, -B: S.Tm, -q: S.Q, -C0: S.Tm, -D: S.Tm, fa: F.Fall(bk, p, A, B, q, C0, D)) -> S.Fits<bk, C0, A>:
  (e, (fd, fc)) = fa
  fd

# A lambda
# --------

# a + lambda's domain has kind Data
def when.so(-bk: S.Book, -A0: S.Tm, dA: S.When<True{}, S.Typed<bk, [], A0, S.T2()>>) -> S.Typed<bk, [], A0, S.T2()>:
  match dA:
    case S.When.not{e0}:
      E.no(S.Typed<bk, [], A0, S.T2()>, Equal.sym(Bool, True{}, False{}, e0))
    case S.When.so{k}:
      k

def lam.c2(+bk: S.Book, +w: S.WellTyped(bk), p: S.Q, +q: S.Q, +x: S.Tm, +A: S.Tm, -p0: S.Q, +A0: S.Tm, +lv: {S.q.live(q) == S.q.live(p) : Bool}, dA: S.When<S.q.eq(p, S.Q2{}), S.Typed<bk, [], A0, S.T2()>>, fd: S.Fits<bk, A, A0>, dx: S.Typed<bk, [], x, A>, vx: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}) -> {Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))) == True{} : Bool}:
  match p:
    case S.Q0{}:
      Cl.and.i(S.same(False{}, S.q.live(q)), True{}, same.of(S.q.live(q), False{}, lv), {==})
    case S.Q1{}:
      Cl.and.i(S.same(True{}, S.q.live(q)), True{}, same.of(S.q.live(q), True{}, lv), {==})
    case S.Q2{}:
      Cl.and.i(S.same(True{}, S.q.live(q)), S.data(x), same.of(S.q.live(q), True{}, lv),
        Dt.data(bk, w, x, A0, or.live(S.q.live(q), S.val(x, False{}, bk), lv, vx), S.Typed.conv{A, dx, fd}, when.so(bk, A0, dA)))

# A lambda meets its argument as the walk and the evaluator ask.
def lam.cond(+bk: S.Book, +w: S.WellTyped(bk), +p: S.Q, -f: S.Tm, +q: S.Q, +x: S.Tm, +A: S.Tm, +B: S.Tm, g: Gn.GLam<bk, [], p, f, S.All{q, A, B}>, dx: S.Typed<bk, [], x, A>, vx: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}) -> {Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))) == True{} : Bool}:
  match g:
    case Gn.GLam{p0, +A0, B0, lv, dA, df, +fit}:
      lam.c2(bk, w, p, q, x, A, p0, A0,
        (%fall.q(bk, p0, A0, B0, q, A, B, F.fits.all(bk, p0, A0, B0, q, A, B, fit)) : {S.q.live(_) == S.q.live(p) : Bool}; lv),
        dA, fall.d(bk, p0, A0, B0, q, A, B, F.fits.all(bk, p0, A0, B0, q, A, B, fit)), dx, vx)

# A pair match
# ------------

def prj.lv(+bk: S.Book, -h: S.Tm, +q: S.Q, +A: S.Tm, +B: S.Tm, g: Gn.GPrj<bk, [], h, S.All{q, A, B}>) -> {S.q.live(q) == True{} : Bool}:
  match g:
    case Gn.GPrj{q0, r, A0, B0, P0, lv, dh, fit}:
      %fall.q(bk, q0, S.Sig{r, A0, B0}, P0, q, A, B, F.fits.all(bk, q0, S.Sig{r, A0, B0}, P0, q, A, B, fit)) : {S.q.live(_) == True{} : Bool}
      lv

# its argument, a value, is a pair
def prj.vt(+bk: S.Book, +w: S.WellTyped(bk), -h: S.Tm, +q: S.Q, +x: S.Tm, +A: S.Tm, +B: S.Tm, g: Gn.GPrj<bk, [], h, S.All{q, A, B}>, +dx: S.Typed<bk, [], x, A>, +vx: {S.val(x, False{}, bk) == True{} : Bool}) -> {C.vt(x) == 9n : Nat}:
  match g:
    case Gn.GPrj{q0, +r, +A0, +B0, P0, lv, dh, fit}:
      C.vform(bk, w, x, S.Sig{r, A0, B0}, S.Sig{r, A0, B0}, vx,
        S.Typed.conv{A, dx, fall.d(bk, q0, S.Sig{r, A0, B0}, P0, q, A, B, F.fits.all(bk, q0, S.Sig{r, A0, B0}, P0, q, A, B, fit))},
        K.refl(bk, S.Sig{r, A0, B0}), {==})

# A label match
# -------------

def mat.lv(+bk: S.Book, -k: Nat, -h: S.Tm, -m: S.Tm, +q: S.Q, +A: S.Tm, +B: S.Tm, g: Gn.GMat<bk, [], k, h, m, S.All{q, A, B}>) -> {S.q.live(q) == True{} : Bool}:
  match g:
    case Gn.GMat{q0, ks, P0, lv, mm, dh, dm, fit}:
      %fall.q(bk, q0, S.Enu{ks}, P0, q, A, B, F.fits.all(bk, q0, S.Enu{ks}, P0, q, A, B, fit)) : {S.q.live(_) == True{} : Bool}
      lv

# its argument, a value, is a label
def mat.vt(+bk: S.Book, +w: S.WellTyped(bk), -k: Nat, -h: S.Tm, -m: S.Tm, +q: S.Q, +x: S.Tm, +A: S.Tm, +B: S.Tm, g: Gn.GMat<bk, [], k, h, m, S.All{q, A, B}>, +dx: S.Typed<bk, [], x, A>, +vx: {S.val(x, False{}, bk) == True{} : Bool}) -> {C.vt(x) == 12n : Nat}:
  match g:
    case Gn.GMat{q0, +ks, P0, lv, mm, dh, dm, fit}:
      C.vform(bk, w, x, S.Enu{ks}, S.Enu{ks}, vx,
        S.Typed.conv{A, dx, fall.d(bk, q0, S.Enu{ks}, P0, q, A, B, F.fits.all(bk, q0, S.Enu{ks}, P0, q, A, B, fit))},
        K.refl(bk, S.Enu{ks}), {==})

# The match on no label
# ---------------------

def efq.lv(+bk: S.Book, +q: S.Q, +A: S.Tm, +B: S.Tm, g: G2.GEfq<bk, S.All{q, A, B}>) -> {S.q.live(q) == True{} : Bool}:
  match g:
    case G2.GEfq{q0, P0, lv, fit}:
      %fall.q(bk, q0, S.Enu{[]}, P0, q, A, B, F.fits.all(bk, q0, S.Enu{[]}, P0, q, A, B, fit)) : {S.q.live(_) == True{} : Bool}
      lv

# it has no argument that is a value
def efq.no(+bk: S.Book, +w: S.WellTyped(bk), +q: S.Q, +x: S.Tm, +A: S.Tm, +B: S.Tm, g: G2.GEfq<bk, S.All{q, A, B}>, +dx: S.Typed<bk, [], x, A>, +vx: {S.val(x, False{}, bk) == True{} : Bool}) -> Empty:
  match g:
    case G2.GEfq{q0, P0, lv, fit}:
      C.empty(bk, w, x, vx, S.Typed.conv{A, dx, fall.d(bk, q0, S.Enu{[]}, P0, q, A, B, F.fits.all(bk, q0, S.Enu{[]}, P0, q, A, B, fit))})

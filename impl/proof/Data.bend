import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Tm.bend as T
import ./Inst.bend as I
import ./Closed.bend as Cl
import ./Conv.bend as K
import ./Fit.bend as F
import ./Gen.bend as Gn
import ./TSub.bend as X
import ./Canon.bend as C
import ./Kinds.bend as Kd

# LAW (data): a value of a Data type is data (upstream's canon_data). A
# closed value's type is fitted by a type of the value's form's
# (Canon.vfit). A type that is a kind or a function type fits no type of
# kind Data: what it fits has its form (fits.tag), a type of that form
# has the kind Type and no other (kind.gen), and Type does not fit Data
# (Kinds.fits.data). So a value at a Data type is no type, no lambda, no
# match and no call: it is a label, a proof, or a pair; and a pair's type
# is then a pair type of kind Data, whose fields' types are of kind Data
# where they are live, so its live fields are data, by induction.

# What a type fits has its form
# -----------------------------

# T0 converts with a type of form n.
type TR<-bk: S.Book, -T0: S.Tm, -n: Nat> is Data:
  TR{X: S.Tm, c: S.Conv<bk, T0, X>, tg: {T.tag(X) == n : Nat}}

def tr.w(-bk: S.Book, -T0: S.Tm, -n: Nat, r: TR<bk, T0, n>) -> S.Tm:
  match r:
    case TR{X, c, tg}:
      X

def tr.c(-bk: S.Book, -T0: S.Tm, -n: Nat, r: TR<bk, T0, n>) -> S.Conv<bk, T0, tr.w(bk, T0, n, r)>:
  match r:
    case TR{X, c, tg}:
      c

def tr.t(-bk: S.Book, -T0: S.Tm, -n: Nat, r: TR<bk, T0, n>) -> {T.tag(tr.w(bk, T0, n, r)) == n : Nat}:
  match r:
    case TR{X, c, tg}:
      tg

def tre(-bk: S.Book, -T0: S.Tm, X: S.Tm, eT: {T0 == X : S.Tm}) -> S.Conv<bk, T0, X>:
  %Equal.sym(S.Tm, T0, X, eT) : S.Conv<bk, _, X>
  K.refl(bk, X)

# Where U fits T0 and converts with a type Y of a form that stays, T0
# converts with a type of that form (the other half of upstream's fits_at,
# as far as the form). By induction on the fit.
def fits.tag(+bk: S.Book, -U: S.Tm, -T0: S.Tm, f: S.Fits<bk, U, T0>, +Y: S.Tm, +c: S.Conv<bk, U, Y>, +sy: {K.stn(T.tag(Y)) == True{} : Bool}) -> TR<bk, T0, T.tag(Y)>:
  match f:
    case S.Fits.conv{c0}:
      TR{Y, K.trans(bk, T0, U, Y, K.sym(bk, U, T0, c0), c), {==}}
    case S.Fits.typ{g, +h, ge, eU, eT}:
      TR{S.Typ{h}, tre(bk, T0, S.Typ{h}, eT), F.conv.tag(bk, S.Typ{g}, Y, (%eU : S.Conv<bk, _, Y>; c), {==}, sy)}
    case S.Fits.enu{ks, +js, mm, eU, eT}:
      TR{S.Enu{js}, tre(bk, T0, S.Enu{js}, eT), F.conv.tag(bk, S.Enu{ks}, Y, (%eU : S.Conv<bk, _, Y>; c), {==}, sy)}
    case S.Fits.all{+q, a, b, +x, +y, dom, cod, eU, eT}:
      TR{S.All{q, x, y}, tre(bk, T0, S.All{q, x, y}, eT), F.conv.tag(bk, S.All{q, a, b}, Y, (%eU : S.Conv<bk, _, Y>; c), {==}, sy)}
    case S.Fits.trans{m, +l, r}:
      %tr.t(bk, m, T.tag(Y), fits.tag(bk, U, m, l, Y, c, sy)) : TR<bk, T0, _>
      fits.tag(bk, m, T0, r, tr.w(bk, m, T.tag(Y), fits.tag(bk, U, m, l, Y, c, sy)), tr.c(bk, m, T.tag(Y), fits.tag(bk, U, m, l, Y, c, sy)),
        (%Equal.sym(Nat, T.tag(tr.w(bk, m, T.tag(Y), fits.tag(bk, U, m, l, Y, c, sy))), T.tag(Y), tr.t(bk, m, T.tag(Y), fits.tag(bk, U, m, l, Y, c, sy))) : {K.stn(_) == True{} : Bool}; sy))

# What a type that converts with a pair type fits converts with it.
def sig.fits(+bk: S.Book, -U: S.Tm, -T0: S.Tm, f: S.Fits<bk, U, T0>, -q: S.Q, -a: S.Tm, -b: S.Tm, +c: S.Conv<bk, U, S.Sig{q, a, b}>) -> S.Conv<bk, T0, S.Sig{q, a, b}>:
  match f:
    case S.Fits.conv{c0}:
      K.trans(bk, T0, U, S.Sig{q, a, b}, K.sym(bk, U, T0, c0), c)
    case S.Fits.typ{g, h, ge, eU, eT}:
      Empty.absurd(S.Conv<bk, T0, S.Sig{q, a, b}>, K.clash(bk, S.Typ{g}, S.Sig{q, a, b}, (%eU : S.Conv<bk, _, S.Sig{q, a, b}>; c), 4n, 9n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.enu{ks, js, mm, eU, eT}:
      Empty.absurd(S.Conv<bk, T0, S.Sig{q, a, b}>, K.clash(bk, S.Enu{ks}, S.Sig{q, a, b}, (%eU : S.Conv<bk, _, S.Sig{q, a, b}>; c), 12n, 9n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.all{p, x, y, z, o, dom, cod, eU, eT}:
      Empty.absurd(S.Conv<bk, T0, S.Sig{q, a, b}>, K.clash(bk, S.All{p, x, y}, S.Sig{q, a, b}, (%eU : S.Conv<bk, _, S.Sig{q, a, b}>; c), 6n, 9n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.trans{m, l, r}:
      sig.fits(bk, m, T0, r, q, a, b, sig.fits(bk, U, m, l, q, a, b, c))

# No kind and no function type has kind Data
# ------------------------------------------

# a kind, or a function type
def kf(t: S.Tm) -> Bool:
  match t:
    case S.Var{i}:
      False{}
    case S.Ref{r}:
      False{}
    case S.Ann{y, z}:
      False{}
    case S.Let{l, y, z}:
      False{}
    case S.Typ{y}:
      True{}
    case S.Min{y, z}:
      False{}
    case S.All{l, y, z}:
      True{}
    case S.Lam{l, y}:
      False{}
    case S.Ap{l, y, z}:
      False{}
    case S.Sig{l, y, z}:
      False{}
    case S.Tup{l, y, z}:
      False{}
    case S.Prj{y}:
      False{}
    case S.Enu{ks}:
      False{}
    case S.Lab{l}:
      False{}
    case S.Mat{l, y, z}:
      False{}
    case S.Efq{}:
      False{}
    case S.Eql{y, z, o}:
      False{}
    case S.Rfl{}:
      False{}
    case S.Rwt{y, z, o}:
      False{}

def nk(-X: Type, -t: S.Tm, -t2: S.Tm, et: {t == t2 : S.Tm}, s: {kf(t) == True{} : Bool}, n: {kf(t2) == False{} : Bool}) -> X:
  F.no.ft(X, Equal.trans(Bool, False{}, kf(t2), True{}, Equal.sym(Bool, kf(t2), False{}, n), (%et : {kf(_) == True{} : Bool}; s)))

# The type of a kind or a function type is fitted by Type.
def kind.gen(-bk: S.Book, -g: List<&2, S.Tm>, -t: S.Tm, -T0: S.Tm, d: S.Typed<bk, g, t, T0>, s: {kf(t) == True{} : Bool}) -> S.Fits<bk, S.T1(), T0>:
  match d:
    case S.Typed.var{i, a, at, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Var{i}, et, s, {==})
    case S.Typed.ref{k, a, v, sb, at, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Ref{k}, et, s, {==})
    case S.Typed.ann{x, dT, dx, et}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Ann{x, T0}, et, s, {==})
    case S.Typed.let{q, v, f, a, dv, dV, df, et}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Let{q, v, f}, et, s, {==})
    case S.Typed.typ{q, dq, et, eT}:
      Gn.fe(bk, S.T1(), T0, eT)
    case S.Typed.min{a, b, da, db, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Min{a, b}, et, s, {==})
    case S.Typed.all{q, a, b, dA, dB, et, eT}:
      Gn.fe(bk, S.T1(), T0, eT)
    case S.Typed.lam{p, q, a, b, f, lv, dA, df, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Lam{q, f}, et, s, {==})
    case S.Typed.ap{q, f, x, a, b, df, dx, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Ap{q, f, x}, et, s, {==})
    case S.Typed.sig{q, a, b, k, dA, dB, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Sig{q, a, b}, et, s, {==})
    case S.Typed.tup{q, x, y, a, b, da, db, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Tup{q, x, y}, et, s, {==})
    case S.Typed.prj{q, r, h, a, b, mo, lv, dh, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Prj{h}, et, s, {==})
    case S.Typed.enu{ks, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Enu{ks}, et, s, {==})
    case S.Typed.lab{k, ks, mm, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Lab{k}, et, s, {==})
    case S.Typed.mat{q, k, ks, h, m, mo, lv, mm, dh, dm, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Mat{k, h, m}, et, s, {==})
    case S.Typed.efq{q, mo, lv, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Efq{}, et, s, {==})
    case S.Typed.eql{x, y, a, dA, da, db, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Eql{x, y, a}, et, s, {==})
    case S.Typed.rfl{x, y, a, c, et, eT}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Rfl{}, et, s, {==})
    case S.Typed.rwt{e, mo, f, x, y, a, de, dP, fit, df, et}:
      nk(S.Fits<bk, S.T1(), T0>, t, S.Rwt{e, mo, f}, et, s, {==})
    case S.Typed.conv{U0, d2, fit}:
      S.Fits.trans{U0, kind.gen(bk, g, t, U0, d2, s), fit}

# Type does not fit Data: 1n is not 2n.
def nk.fin(+bk: S.Book, f: S.Fits<bk, S.T1(), S.T2()>) -> Empty:
  K.ne(1n, 2n, Kd.conv.lab(bk, 1n, 2n, Kd.conv.typ(bk, S.Lab{1n}, S.Lab{2n}, Kd.fits.data(bk, S.T1(), S.T2(), f, K.refl(bk, S.T2())))), {==})

# n is the form of a kind (4n) or of a function type (6n)
def k46(+n: Nat) -> Bool:
  Bool.or(Nat.is_eq(n, 4n), Nat.is_eq(n, 6n))

def nk.at(+bk: S.Book, +m: S.Tm, -n: Nat, e: {T.tag(m) == n : Nat}, kn: {k46(n) == True{} : Bool}, d: S.Typed<bk, [], m, S.T2()>) -> Empty:
  match m:
    case S.Typ{y}:
      nk.fin(bk, kind.gen(bk, [], S.Typ{y}, S.T2(), d, {==}))
    case S.All{l, y, z}:
      nk.fin(bk, kind.gen(bk, [], S.All{l, y, z}, S.T2(), d, {==}))
    case S.Var{i}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Var{i}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Ref{r}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Ref{r}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Ann{y, z}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Ann{y, z}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Let{l, y, z}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Let{l, y, z}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Min{y, z}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Min{y, z}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Lam{l, y}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Lam{l, y}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Ap{l, y, z}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Ap{l, y, z}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Sig{l, y, z}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Sig{l, y, z}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Tup{l, y, z}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Tup{l, y, z}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Prj{y}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Prj{y}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Enu{ks}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Enu{ks}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Lab{l}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Lab{l}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Mat{l, y, z}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Mat{l, y, z}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Efq{}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Efq{}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Eql{y, z, o}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Eql{y, z, o}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Rfl{}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Rfl{}), n, e) : {k46(_) == True{} : Bool}; kn))
    case S.Rwt{y, z, o}:
      F.no.ft(Empty, (%Equal.sym(Nat, T.tag(S.Rwt{y, z, o}), n, e) : {k46(_) == True{} : Bool}; kn))

def nk.conv(+bk: S.Book, +w: S.WellTyped(bk), -T0: S.Tm, -X: S.Tm, -n: Nat, c: S.Conv<bk, T0, X>, +tg: {T.tag(X) == n : Nat}, +sn: {K.stn(n) == True{} : Bool}, kn: {k46(n) == True{} : Bool}, +k: S.Typed<bk, [], T0, S.T2()>) -> Empty:
  match c:
    case S.Conv{+m, l, r}:
      nk.at(bk, m, n,
        Equal.trans(Nat, T.tag(m), T.tag(X), n, Equal.sym(Nat, T.tag(X), T.tag(m), K.pars.tag(bk, X, m, r, (%Equal.sym(Nat, T.tag(X), n, tg) : {K.stn(_) == True{} : Bool}; sn))), tg),
        kn, C.pars.sr(bk, w, [], T0, m, S.T2(), l, k))

def nk.tr(+bk: S.Book, +w: S.WellTyped(bk), -T0: S.Tm, -n: Nat, r: TR<bk, T0, n>, +sn: {K.stn(n) == True{} : Bool}, kn: {k46(n) == True{} : Bool}, +k: S.Typed<bk, [], T0, S.T2()>) -> Empty:
  match r:
    case TR{X, c, +tg}:
      nk.conv(bk, w, T0, X, n, c, tg, sn, kn, k)

# A type of kind Data is fitted by no kind and no function type.
def nokind(+bk: S.Book, +w: S.WellTyped(bk), -T0: S.Tm, -n: Nat, r: C.VF<bk, n, T0>, +sn: {K.stn(n) == True{} : Bool}, kn: {k46(n) == True{} : Bool}, +k: S.Typed<bk, [], T0, S.T2()>) -> Empty:
  match r:
    case C.VF{+U, fit, +tg}:
      nk.tr(bk, w, T0, n,
        (%tg : TR<bk, T0, _>; fits.tag(bk, U, T0, fit, U, K.refl(bk, U), (%Equal.sym(Nat, T.tag(U), n, tg) : {K.stn(_) == True{} : Bool}; sn))),
        sn, kn, k)

# A pair
# ------

# the induction, for a field x: at any type of kind Data
def IH(-bk: S.Book, x: S.Tm) -> Type:
  @-A: S.Tm -> {S.value(bk, x) == True{} : Bool} -> S.Typed<bk, [], x, A> -> S.Typed<bk, [], A, S.T2()> -> {S.data(x) == True{} : Bool}

# The second field's type, at the first field, has the pair type's kind.
def kb(+bk: S.Book, +a: S.Tm, -B2: S.Tm, +k0: S.Tm, x: S.Typed<bk, [], S.inst(B2, a), S.Typ{S.sub(S.shift(k0, 0n, 1n), S.Sb{[a], 0n})}>, cK: S.Conv<bk, k0, S.Lab{2n}>) -> S.Typed<bk, [], S.inst(B2, a), S.T2()>:
  S.Typed.conv{S.Typ{k0}, (%I.ish(k0, 0n, a) : S.Typed<bk, [], S.inst(B2, a), S.Typ{_}>; x), S.Fits.conv{Kd.typ.conv(bk, k0, S.Lab{2n}, cK)}}

# The first field is data where it is live: its type has the pair type's
# kind (a plain field) or Data (a + field).
def tup.q(+bk: S.Book, q: S.Q, +a: S.Tm, -b: S.Tm, -A2: S.Tm, +k0: S.Tm, v: {S.value(bk, S.Tup{q, a, b}) == True{} : Bool}, da: S.Typed<bk, [], a, A2>, dA: S.Typed<bk, [], A2, S.kindof(q, S.Typ{k0})>, cK: S.Conv<bk, k0, S.Lab{2n}>, iha: IH(bk, a), eb: {S.data(b) == True{} : Bool}) -> {S.data(S.Tup{q, a, b}) == True{} : Bool}:
  match q:
    case S.Q0{}:
      eb
    case S.Q1{}:
      Cl.and.i(S.data(a), S.data(b), iha(A2, G.and.l(S.val(a, False{}, bk), S.val(b, False{}, bk), v), da, S.Typed.conv{S.Typ{k0}, dA, S.Fits.conv{Kd.typ.conv(bk, k0, S.Lab{2n}, cK)}}), eb)
    case S.Q2{}:
      Cl.and.i(S.data(a), S.data(b), iha(A2, G.and.l(S.val(a, False{}, bk), S.val(b, False{}, bk), v), da, dA), eb)

# a at the type its own computes to
def at2(-bk: S.Book, +A: S.Tm, +A2: S.Tm, -a: S.Tm, da: S.Typed<bk, [], a, A>, pA: S.Pars<bk, A, A2>) -> S.Typed<bk, [], a, A2>:
  S.Typed.conv{A, da, S.Fits.conv{S.Conv{A2, pA, S.Pars.refl{{==}}}}}

def tup.k(+bk: S.Book, +w: S.WellTyped(bk), +q: S.Q, +a: S.Tm, +b: S.Tm, +A: S.Tm, +B: S.Tm, +A2: S.Tm, +B2: S.Tm, +k0: S.Tm, +v: {S.value(bk, S.Tup{q, a, b}) == True{} : Bool}, +da: S.Typed<bk, [], a, A>, db: S.Typed<bk, [], b, S.inst(B, a)>, +pA: S.Pars<bk, A, A2>, pB: S.Pars<bk, B, B2>, dA: S.Typed<bk, [], A2, S.kindof(q, S.Typ{k0})>, dB: S.Typed<bk, A2 <> [], B2, S.Typ{S.shift(k0, 0n, 1n)}>, +cK: S.Conv<bk, k0, S.Lab{2n}>, iha: IH(bk, a), ihb: IH(bk, b)) -> {S.data(S.Tup{q, a, b}) == True{} : Bool}:
  tup.q(bk, q, a, b, A2, k0, v, at2(bk, A, A2, a, da, pA), dA, cK, iha,
    ihb(S.inst(B2, a), G.and.r(Bool.or(Bool.not(S.q.live(q)), S.val(a, False{}, bk)), S.val(b, False{}, bk), v),
      S.Typed.conv{S.inst(B, a), db, S.Fits.conv{S.Conv{S.inst(B2, a), X.pars.sub(bk, B, B2, pB, S.Sb{[a], 0n}), S.Pars.refl{{==}}}}},
      kb(bk, a, B2, k0, X.inst(bk, [], B2, S.Typ{S.shift(k0, 0n, 1n)}, a, A2, dB, at2(bk, A, A2, a, da, pA)), cK)))

def tup.g(+bk: S.Book, +w: S.WellTyped(bk), +q: S.Q, +a: S.Tm, +b: S.Tm, +A: S.Tm, +B: S.Tm, +A2: S.Tm, +B2: S.Tm, +v: {S.value(bk, S.Tup{q, a, b}) == True{} : Bool}, +da: S.Typed<bk, [], a, A>, db: S.Typed<bk, [], b, S.inst(B, a)>, +pA: S.Pars<bk, A, A2>, pB: S.Pars<bk, B, B2>, g: Gn.GSig<bk, [], q, A2, B2, S.T2()>, iha: IH(bk, a), ihb: IH(bk, b)) -> {S.data(S.Tup{q, a, b}) == True{} : Bool}:
  match g:
    case Gn.GSig{+k0, dA, dB, fit}:
      tup.k(bk, w, q, a, b, A, B, A2, B2, k0, v, da, db, pA, pB, dA, dB,
        Kd.conv.typ(bk, k0, S.Lab{2n}, Kd.fits.data(bk, S.Typ{k0}, S.T2(), fit, K.refl(bk, S.T2()))), iha, ihb)

def tup.m(+bk: S.Book, +w: S.WellTyped(bk), +q: S.Q, +a: S.Tm, +b: S.Tm, +A: S.Tm, +B: S.Tm, +m: S.Tm, +v: {S.value(bk, S.Tup{q, a, b}) == True{} : Bool}, +da: S.Typed<bk, [], a, A>, db: S.Typed<bk, [], b, S.inst(B, a)>, x: {m == S.Sig{q, T.c1(m), T.c2(m)} : S.Tm} & (S.Pars<bk, A, T.c1(m)> & S.Pars<bk, B, T.c2(m)>), km: S.Typed<bk, [], m, S.T2()>, iha: IH(bk, a), ihb: IH(bk, b)) -> {S.data(S.Tup{q, a, b}) == True{} : Bool}:
  (em, (pA, pB)) = x
  tup.g(bk, w, q, a, b, A, B, T.c1(m), T.c2(m), v, da, db, pA, pB,
    Gn.sig(bk, [], q, T.c1(m), T.c2(m), S.T2(), (%em : S.Typed<bk, [], _, S.T2()>; km)), iha, ihb)

def tup.c(+bk: S.Book, +w: S.WellTyped(bk), +q: S.Q, +a: S.Tm, +b: S.Tm, +A: S.Tm, +B: S.Tm, -T0: S.Tm, +v: {S.value(bk, S.Tup{q, a, b}) == True{} : Bool}, +da: S.Typed<bk, [], a, A>, db: S.Typed<bk, [], b, S.inst(B, a)>, c: S.Conv<bk, T0, S.Sig{q, A, B}>, +k: S.Typed<bk, [], T0, S.T2()>, iha: IH(bk, a), ihb: IH(bk, b)) -> {S.data(S.Tup{q, a, b}) == True{} : Bool}:
  match c:
    case S.Conv{+m, l, r}:
      tup.m(bk, w, q, a, b, A, B, m, v, da, db, F.pars.sig(bk, S.Sig{q, A, B}, m, r, q, A, B, {==}), C.pars.sr(bk, w, [], T0, m, S.T2(), l, k), iha, ihb)

# A pair at a type of kind Data: the type converts with the pair type its
# rule gave it, which so has kind Data, as far as both compute.
def tup(+bk: S.Book, +w: S.WellTyped(bk), +q: S.Q, +a: S.Tm, +b: S.Tm, -T0: S.Tm, +v: {S.value(bk, S.Tup{q, a, b}) == True{} : Bool}, g: Gn.GTup<bk, [], q, a, b, T0>, +k: S.Typed<bk, [], T0, S.T2()>, iha: IH(bk, a), ihb: IH(bk, b)) -> {S.data(S.Tup{q, a, b}) == True{} : Bool}:
  match g:
    case Gn.GTup{+A, +B, da, db, fit}:
      tup.c(bk, w, q, a, b, A, B, T0, v, da, db, sig.fits(bk, S.Sig{q, A, B}, T0, fit, q, A, B, K.refl(bk, S.Sig{q, A, B})), k, iha, ihb)

# The law
# -------

# By induction on the value.
def data(+bk: S.Book, +w: S.WellTyped(bk), +t: S.Tm, -T0: S.Tm, v: {S.value(bk, t) == True{} : Bool}, d: S.Typed<bk, [], t, T0>, k: S.Typed<bk, [], T0, S.T2()>) -> {S.data(t) == True{} : Bool}:
  match t:
    case S.Lab{l}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Tup{q, a, b}:
      tup(bk, w, q, a, b, T0, v, Gn.tup(bk, [], q, a, b, T0, d), k,
        A => va => da => ka => data(bk, w, a, A, va, da, ka),
        B => vb => db => kb => data(bk, w, b, B, vb, db, kb))
    case S.Ref{r}:
      Empty.absurd({S.data(S.Ref{r}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Ref{r}), C.vfit(bk, w, S.Ref{r}, T0, v, d), {==}, {==}, k))
    case S.Typ{y}:
      Empty.absurd({S.data(S.Typ{y}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Typ{y}), C.vfit(bk, w, S.Typ{y}, T0, v, d), {==}, {==}, k))
    case S.All{l, y, z}:
      Empty.absurd({S.data(S.All{l, y, z}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.All{l, y, z}), C.vfit(bk, w, S.All{l, y, z}, T0, v, d), {==}, {==}, k))
    case S.Lam{l, y}:
      Empty.absurd({S.data(S.Lam{l, y}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Lam{l, y}), C.vfit(bk, w, S.Lam{l, y}, T0, v, d), {==}, {==}, k))
    case S.Ap{l, y, z}:
      Empty.absurd({S.data(S.Ap{l, y, z}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Ap{l, y, z}), C.vfit(bk, w, S.Ap{l, y, z}, T0, v, d), {==}, {==}, k))
    case S.Sig{l, y, z}:
      Empty.absurd({S.data(S.Sig{l, y, z}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Sig{l, y, z}), C.vfit(bk, w, S.Sig{l, y, z}, T0, v, d), {==}, {==}, k))
    case S.Prj{y}:
      Empty.absurd({S.data(S.Prj{y}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Prj{y}), C.vfit(bk, w, S.Prj{y}, T0, v, d), {==}, {==}, k))
    case S.Enu{ks}:
      Empty.absurd({S.data(S.Enu{ks}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Enu{ks}), C.vfit(bk, w, S.Enu{ks}, T0, v, d), {==}, {==}, k))
    case S.Mat{l, y, z}:
      Empty.absurd({S.data(S.Mat{l, y, z}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Mat{l, y, z}), C.vfit(bk, w, S.Mat{l, y, z}, T0, v, d), {==}, {==}, k))
    case S.Efq{}:
      Empty.absurd({S.data(S.Efq{}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Efq{}), C.vfit(bk, w, S.Efq{}, T0, v, d), {==}, {==}, k))
    case S.Eql{y, z, o}:
      Empty.absurd({S.data(S.Eql{y, z, o}) == True{} : Bool}, nokind(bk, w, T0, C.vt(S.Eql{y, z, o}), C.vfit(bk, w, S.Eql{y, z, o}, T0, v, d), {==}, {==}, k))
    case S.Var{i}:
      F.no.ft({S.data(S.Var{i}) == True{} : Bool}, v)
    case S.Ann{y, z}:
      F.no.ft({S.data(S.Ann{y, z}) == True{} : Bool}, v)
    case S.Let{l, y, z}:
      F.no.ft({S.data(S.Let{l, y, z}) == True{} : Bool}, v)
    case S.Min{y, z}:
      F.no.ft({S.data(S.Min{y, z}) == True{} : Bool}, v)
    case S.Rwt{y, z, o}:
      F.no.ft({S.data(S.Rwt{y, z, o}) == True{} : Bool}, v)

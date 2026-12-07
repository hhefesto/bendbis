import Base
import ../../Spec.bend as S
import ./Tm.bend as T
import ./Conv.bend as K

# Generation (upstream's gen): what the typing of a term of a given form
# says. A typing ends with the rule of the term's form, then any number of
# Typed.conv, so a lambda at a type T has a function type that fits T, a
# typed body under its domain, and the rule's side conditions; and so of a
# pair, a pair match, a label match, a label and a pair type. (Printed by
# impl/proof/gen.sh, which says how.)

type GLam<-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -f: S.Tm, -T0: S.Tm> is Data:
  GLam{p: S.Q, A: S.Tm, B: S.Tm, lv: {S.q.live(p) == S.q.live(q) : Bool}, dA: S.When<S.q.eq(q, S.Q2{}), S.Typed<bk, g, A, S.T2()>>, df: S.Typed<bk, A <> g, f, B>, fit: S.Fits<bk, S.All{p, A, B}, T0>}

type GTup<-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, -T0: S.Tm> is Data:
  GTup{A: S.Tm, B: S.Tm, da: S.Typed<bk, g, a, A>, db: S.Typed<bk, g, b, S.inst(B, a)>, fit: S.Fits<bk, S.Sig{q, A, B}, T0>}

type GPrj<-bk: S.Book, -g: List<&2, S.Tm>, -h: S.Tm, -T0: S.Tm> is Data:
  GPrj{q: S.Q, r: S.Q, A: S.Tm, B: S.Tm, P: S.Tm, lv: {S.q.live(q) == True{} : Bool}, dh: S.Typed<bk, g, h, S.All{S.q.fld(r, q), A, S.All{q, B, S.sub(P, S.sb.tup(r))}}>, fit: S.Fits<bk, S.All{q, S.Sig{r, A, B}, P}, T0>}

type GMat<-bk: S.Book, -g: List<&2, S.Tm>, -k: Nat, -h: S.Tm, -m: S.Tm, -T0: S.Tm> is Data:
  GMat{q: S.Q, ks: List<&2, Nat>, P: S.Tm, lv: {S.q.live(q) == True{} : Bool}, mm: {S.mem(ks, k) == True{} : Bool}, dh: S.Typed<bk, g, h, S.inst(P, S.Lab{k})>, dm: S.Typed<bk, g, m, S.All{q, S.Enu{S.del(ks, k)}, P}>, fit: S.Fits<bk, S.All{q, S.Enu{ks}, P}, T0>}

type GLab<-bk: S.Book, -k: Nat, -T0: S.Tm> is Data:
  GLab{ks: List<&2, Nat>, mm: {S.mem(ks, k) == True{} : Bool}, fit: S.Fits<bk, S.Enu{ks}, T0>}

type GSig<-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, -T0: S.Tm> is Data:
  GSig{k: S.Tm, dA: S.Typed<bk, g, a, S.kindof(q, S.Typ{k})>, dB: S.Typed<bk, a <> g, b, S.Typ{S.shift(k, 0n, 1n)}>, fit: S.Fits<bk, S.Typ{k}, T0>}

# what generation says of t, by its form
def Gen(-bk: S.Book, -g: List<&2, S.Tm>, t: S.Tm, -T0: S.Tm) -> Type:
  match t:
    case S.Lam{q, f}:
      GLam<bk, g, q, f, T0>
    case S.Tup{q, a, b}:
      GTup<bk, g, q, a, b, T0>
    case S.Prj{h}:
      GPrj<bk, g, h, T0>
    case S.Mat{k, h, m}:
      GMat<bk, g, k, h, m, T0>
    case S.Lab{k}:
      GLab<bk, k, T0>
    case S.Sig{q, a, b}:
      GSig<bk, g, q, a, b, T0>
    case o:
      Unit

def gmv(-bk: S.Book, -g: List<&2, S.Tm>, -t: S.Tm, -t2: S.Tm, -T0: S.Tm, e: {t == t2 : S.Tm}, x: Gen(bk, g, t2, T0)) -> Gen(bk, g, t, T0):
  %Equal.sym(S.Tm, t, t2, e) : Gen(bk, g, _, T0)
  x

# a type that T0 is fits it
def fe(-bk: S.Book, U: S.Tm, -T0: S.Tm, eT: {T0 == U : S.Tm}) -> S.Fits<bk, U, T0>:
  S.Fits.conv{(%Equal.sym(S.Tm, T0, U, eT) : S.Conv<bk, U, _>; K.refl(bk, U))}

# Through one more Typed.conv
def glam.up(-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -f: S.Tm, U: S.Tm, -T0: S.Tm, x: GLam<bk, g, q, f, U>, fit: S.Fits<bk, U, T0>) -> GLam<bk, g, q, f, T0>:
  match x:
    case GLam{p, A, B, lv, dA, df, f0}:
      GLam{p, A, B, lv, dA, df, S.Fits.trans{U, f0, fit}}

def gtup.up(-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, U: S.Tm, -T0: S.Tm, x: GTup<bk, g, q, a, b, U>, fit: S.Fits<bk, U, T0>) -> GTup<bk, g, q, a, b, T0>:
  match x:
    case GTup{A, B, da, db, f0}:
      GTup{A, B, da, db, S.Fits.trans{U, f0, fit}}

def gprj.up(-bk: S.Book, -g: List<&2, S.Tm>, -h: S.Tm, U: S.Tm, -T0: S.Tm, x: GPrj<bk, g, h, U>, fit: S.Fits<bk, U, T0>) -> GPrj<bk, g, h, T0>:
  match x:
    case GPrj{q, r, A, B, P, lv, dh, f0}:
      GPrj{q, r, A, B, P, lv, dh, S.Fits.trans{U, f0, fit}}

def gmat.up(-bk: S.Book, -g: List<&2, S.Tm>, -k: Nat, -h: S.Tm, -m: S.Tm, U: S.Tm, -T0: S.Tm, x: GMat<bk, g, k, h, m, U>, fit: S.Fits<bk, U, T0>) -> GMat<bk, g, k, h, m, T0>:
  match x:
    case GMat{q, ks, P, lv, mm, dh, dm, f0}:
      GMat{q, ks, P, lv, mm, dh, dm, S.Fits.trans{U, f0, fit}}

def glab.up(-bk: S.Book, -k: Nat, U: S.Tm, -T0: S.Tm, x: GLab<bk, k, U>, fit: S.Fits<bk, U, T0>) -> GLab<bk, k, T0>:
  match x:
    case GLab{ks, mm, f0}:
      GLab{ks, mm, S.Fits.trans{U, f0, fit}}

def gsig.up(-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, U: S.Tm, -T0: S.Tm, x: GSig<bk, g, q, a, b, U>, fit: S.Fits<bk, U, T0>) -> GSig<bk, g, q, a, b, T0>:
  match x:
    case GSig{k, dA, dB, f0}:
      GSig{k, dA, dB, S.Fits.trans{U, f0, fit}}

# A lambda
def lam(-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -f: S.Tm, -T0: S.Tm, d: S.Typed<bk, g, S.Lam{q, f}, T0>) -> GLam<bk, g, q, f, T0>:
  match d:
    case S.Typed.lam{+p, q2, +A, +B, f2, lv, dA, df, et, eT}:
      gmv(bk, g, S.Lam{q, f}, S.Lam{q2, f2}, T0, et, GLam{p, A, B, lv, dA, df, fe(bk, S.All{p, A, B}, T0, eT)})
    case S.Typed.conv{U0, d2, fit}:
      glam.up(bk, g, q, f, U0, T0, lam(bk, g, q, f, U0, d2), fit)
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(GLam<bk, g, q, f, T0>, (%et : T.At(7n, _); Unit{}))

# A pair
def tup(-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, -T0: S.Tm, d: S.Typed<bk, g, S.Tup{q, a, b}, T0>) -> GTup<bk, g, q, a, b, T0>:
  match d:
    case S.Typed.tup{+q2, a2, b2, +A, +B, da, db, et, eT}:
      gmv(bk, g, S.Tup{q, a, b}, S.Tup{q2, a2, b2}, T0, et, GTup{A, B, da, db, fe(bk, S.Sig{q2, A, B}, T0, eT)})
    case S.Typed.conv{U0, d2, fit}:
      gtup.up(bk, g, q, a, b, U0, T0, tup(bk, g, q, a, b, U0, d2), fit)
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(GTup<bk, g, q, a, b, T0>, (%et : T.At(10n, _); Unit{}))

# A pair match
def prj(-bk: S.Book, -g: List<&2, S.Tm>, -h: S.Tm, -T0: S.Tm, d: S.Typed<bk, g, S.Prj{h}, T0>) -> GPrj<bk, g, h, T0>:
  match d:
    case S.Typed.prj{+q, +r, h2, +A, +B, +P, lv, dh, et, eT}:
      gmv(bk, g, S.Prj{h}, S.Prj{h2}, T0, et, GPrj{q, r, A, B, P, lv, dh, fe(bk, S.All{q, S.Sig{r, A, B}, P}, T0, eT)})
    case S.Typed.conv{U0, d2, fit}:
      gprj.up(bk, g, h, U0, T0, prj(bk, g, h, U0, d2), fit)
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(GPrj<bk, g, h, T0>, (%et : T.At(11n, _); Unit{}))

# A label match
def mat(-bk: S.Book, -g: List<&2, S.Tm>, -k: Nat, -h: S.Tm, -m: S.Tm, -T0: S.Tm, d: S.Typed<bk, g, S.Mat{k, h, m}, T0>) -> GMat<bk, g, k, h, m, T0>:
  match d:
    case S.Typed.mat{+q, k2, +ks, h2, m2, +P, lv, mm, dh, dm, et, eT}:
      gmv(bk, g, S.Mat{k, h, m}, S.Mat{k2, h2, m2}, T0, et, GMat{q, ks, P, lv, mm, dh, dm, fe(bk, S.All{q, S.Enu{ks}, P}, T0, eT)})
    case S.Typed.conv{U0, d2, fit}:
      gmat.up(bk, g, k, h, m, U0, T0, mat(bk, g, k, h, m, U0, d2), fit)
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(GMat<bk, g, k, h, m, T0>, (%et : T.At(14n, _); Unit{}))

# A label
def lab(-bk: S.Book, -g: List<&2, S.Tm>, -k: Nat, -T0: S.Tm, d: S.Typed<bk, g, S.Lab{k}, T0>) -> GLab<bk, k, T0>:
  match d:
    case S.Typed.lab{k2, +ks, mm, et, eT}:
      gmv(bk, g, S.Lab{k}, S.Lab{k2}, T0, et, GLab{ks, mm, fe(bk, S.Enu{ks}, T0, eT)})
    case S.Typed.conv{U0, d2, fit}:
      glab.up(bk, k, U0, T0, lab(bk, g, k, U0, d2), fit)
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(GLab<bk, k, T0>, (%et : T.At(13n, _); Unit{}))

# A pair type
def sig(-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, -T0: S.Tm, d: S.Typed<bk, g, S.Sig{q, a, b}, T0>) -> GSig<bk, g, q, a, b, T0>:
  match d:
    case S.Typed.sig{q2, a2, b2, +k, dA, dB, et, eT}:
      gmv(bk, g, S.Sig{q, a, b}, S.Sig{q2, a2, b2}, T0, et, GSig{k, dA, dB, fe(bk, S.Typ{k}, T0, eT)})
    case S.Typed.conv{U0, d2, fit}:
      gsig.up(bk, g, q, a, b, U0, T0, sig(bk, g, q, a, b, U0, d2), fit)
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(GSig<bk, g, q, a, b, T0>, (%et : T.At(9n, _); Unit{}))

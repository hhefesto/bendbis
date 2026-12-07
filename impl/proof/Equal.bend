import Base
import ../../Spec.bend as S
import ./Tm.bend as T
import ./Conv.bend as K

# {==} proves {a == b : T} only where a and b convert (law equal).

# What fits an equality type converts with it: of the ways a type fits
# another, the three that are not conversion are between kinds, between
# sets of labels and between function types, and none of those converts
# with an equality type.
def fits.eql(+bk: S.Book, -U: S.Tm, -X: S.Tm, -a: S.Tm, -b: S.Tm, -A: S.Tm, f: S.Fits<bk, U, X>, h: S.Conv<bk, X, S.Eql{a, b, A}>) -> S.Conv<bk, U, S.Eql{a, b, A}>:
  match f:
    case S.Fits.conv{c}:
      K.trans(bk, U, X, S.Eql{a, b, A}, c, h)
    case S.Fits.typ{g, k, ge, eU, eT}:
      Empty.absurd(S.Conv<bk, U, S.Eql{a, b, A}>, K.clash(bk, S.Typ{k}, S.Eql{a, b, A}, (%eT : S.Conv<bk, _, S.Eql{a, b, A}>; h), 4n, 16n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.enu{ks, js, ok, eU, eT}:
      Empty.absurd(S.Conv<bk, U, S.Eql{a, b, A}>, K.clash(bk, S.Enu{js}, S.Eql{a, b, A}, (%eT : S.Conv<bk, _, S.Eql{a, b, A}>; h), 12n, 16n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.all{q, A2, B2, C, D, dom, cod, eU, eT}:
      Empty.absurd(S.Conv<bk, U, S.Eql{a, b, A}>, K.clash(bk, S.All{q, C, D}, S.Eql{a, b, A}, (%eT : S.Conv<bk, _, S.Eql{a, b, A}>; h), 6n, 16n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.trans{M, l, r}:
      fits.eql(bk, U, M, a, b, A, l, fits.eql(bk, M, X, a, b, A, r, h))

def rfl.fin(+bk: S.Book, -a: S.Tm, -b: S.Tm, -x: S.Tm, -y: S.Tm, c: S.Conv<bk, x, y>, pr: S.Conv<bk, x, a> & S.Conv<bk, y, b>) -> S.Conv<bk, a, b>:
  (ca, cb) = pr
  K.trans(bk, a, x, b, K.sym(bk, x, a, ca), K.trans(bk, x, y, b, c, cb))

# {==} at a type that converts with {a == b : A}: a and b convert.
def rfl.conv(+bk: S.Book, -g: List<&2, S.Tm>, -X: S.Tm, -a: S.Tm, -b: S.Tm, -A: S.Tm, d: S.Typed<bk, g, S.Rfl{}, X>, h: S.Conv<bk, X, S.Eql{a, b, A}>) -> S.Conv<bk, a, b>:
  match d:
    case S.Typed.rfl{x, y, Y, c, et, eT}:
      rfl.fin(bk, a, b, x, y, c, K.conv.eql(bk, x, y, Y, a, b, A, (%eT : S.Conv<bk, _, S.Eql{a, b, A}>; h)))
    case S.Typed.conv{U, d2, fit}:
      rfl.conv(bk, g, U, a, b, A, d2, fits.eql(bk, U, X, a, b, A, fit, h))
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(S.Conv<bk, a, b>, (%et : T.At(17n, _); Unit{}))

def equal(+bk: S.Book, -g: List<&2, S.Tm>, +a: S.Tm, +b: S.Tm, +A: S.Tm, d: S.Typed<bk, g, S.Rfl{}, S.Eql{a, b, A}>) -> S.Conv<bk, a, b>:
  rfl.conv(bk, g, S.Eql{a, b, A}, a, b, A, d, K.refl(bk, S.Eql{a, b, A}))

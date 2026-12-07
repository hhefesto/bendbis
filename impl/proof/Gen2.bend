import Base
import ../../Spec.bend as S
import ./Tm.bend as T
import ./TSub.bend as X
import ./Gen.bend as Gn

# Generation, three forms more (see Gen.bend): what the typing of an
# application, of a def's name and of the match on no label says; that no
# variable is typed where none is in scope (upstream's no_var); and what
# the typing of a term on arguments says of the first (upstream's
# spine_arg). (Printed by impl/proof/gen2.sh, which says how.)

type GAp<-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -f: S.Tm, -x: S.Tm, -T0: S.Tm> is Data:
  GAp{A: S.Tm, B: S.Tm, df: S.Typed<bk, g, f, S.All{q, A, B}>, dx: S.Typed<bk, g, x, A>, fit: S.Fits<bk, S.inst(B, x), T0>}

type GRef<-bk: S.Book, -k: Nat, -T0: S.Tm> is Data:
  GRef{D: S.Tm, v: S.Tm, s: S.Sb, at: {List.get(&2, S.Def, bk, k) == Some{S.Def{D, v}} : Maybe<&2, S.Def>}, fit: S.Fits<bk, S.sub(D, s), T0>}

type GEfq<-bk: S.Book, -T0: S.Tm> is Data:
  GEfq{q: S.Q, P: S.Tm, lv: {S.q.live(q) == True{} : Bool}, fit: S.Fits<bk, S.All{q, S.Enu{[]}, P}, T0>}

# what generation says of t, by its form
def Gen(-bk: S.Book, -g: List<&2, S.Tm>, t: S.Tm, -T0: S.Tm) -> Type:
  match t:
    case S.Ap{q, f, x}:
      GAp<bk, g, q, f, x, T0>
    case S.Ref{k}:
      GRef<bk, k, T0>
    case S.Efq{}:
      GEfq<bk, T0>
    case o:
      Unit

def gmv(-bk: S.Book, -g: List<&2, S.Tm>, -t: S.Tm, -t2: S.Tm, -T0: S.Tm, e: {t == t2 : S.Tm}, x: Gen(bk, g, t2, T0)) -> Gen(bk, g, t, T0):
  %Equal.sym(S.Tm, t, t2, e) : Gen(bk, g, _, T0)
  x

# Through one more Typed.conv
def gap.up(-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -f: S.Tm, -x: S.Tm, U: S.Tm, -T0: S.Tm, y: GAp<bk, g, q, f, x, U>, fit: S.Fits<bk, U, T0>) -> GAp<bk, g, q, f, x, T0>:
  match y:
    case GAp{A, B, df, dx, f0}:
      GAp{A, B, df, dx, S.Fits.trans{U, f0, fit}}

def gref.up(-bk: S.Book, -k: Nat, U: S.Tm, -T0: S.Tm, y: GRef<bk, k, U>, fit: S.Fits<bk, U, T0>) -> GRef<bk, k, T0>:
  match y:
    case GRef{D, v, s, at, f0}:
      GRef{D, v, s, at, S.Fits.trans{U, f0, fit}}

def gefq.up(-bk: S.Book, U: S.Tm, -T0: S.Tm, y: GEfq<bk, U>, fit: S.Fits<bk, U, T0>) -> GEfq<bk, T0>:
  match y:
    case GEfq{q, P, lv, f0}:
      GEfq{q, P, lv, S.Fits.trans{U, f0, fit}}

# An application
def ap(-bk: S.Book, -g: List<&2, S.Tm>, -q: S.Q, -f: S.Tm, -x: S.Tm, -T0: S.Tm, d: S.Typed<bk, g, S.Ap{q, f, x}, T0>) -> GAp<bk, g, q, f, x, T0>:
  match d:
    case S.Typed.ap{q2, f2, +x2, +A, +B, df, dx, et, eT}:
      gmv(bk, g, S.Ap{q, f, x}, S.Ap{q2, f2, x2}, T0, et, GAp{A, B, df, dx, Gn.fe(bk, S.inst(B, x2), T0, eT)})
    case S.Typed.conv{U0, d2, fit}:
      gap.up(bk, g, q, f, x, U0, T0, ap(bk, g, q, f, x, U0, d2), fit)
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(GAp<bk, g, q, f, x, T0>, (%et : T.At(8n, _); Unit{}))

# A def's name
def ref(-bk: S.Book, -g: List<&2, S.Tm>, -k: Nat, -T0: S.Tm, d: S.Typed<bk, g, S.Ref{k}, T0>) -> GRef<bk, k, T0>:
  match d:
    case S.Typed.ref{k2, +D, +v, +s, at, et, eT}:
      gmv(bk, g, S.Ref{k}, S.Ref{k2}, T0, et, GRef{D, v, s, at, Gn.fe(bk, S.sub(D, s), T0, eT)})
    case S.Typed.conv{U0, d2, fit}:
      gref.up(bk, k, U0, T0, ref(bk, g, k, U0, d2), fit)
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(GRef<bk, k, T0>, (%et : T.At(1n, _); Unit{}))

# The match on no label
def efq(-bk: S.Book, -g: List<&2, S.Tm>, -T0: S.Tm, d: S.Typed<bk, g, S.Efq{}, T0>) -> GEfq<bk, T0>:
  match d:
    case S.Typed.efq{+q, +P, lv, et, eT}:
      GEfq{q, P, lv, Gn.fe(bk, S.All{q, S.Enu{[]}, P}, T0, eT)}
    case S.Typed.conv{U0, d2, fit}:
      gefq.up(bk, U0, T0, efq(bk, g, U0, d2), fit)
    case S.Typed.var{f1, f2, f3, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(GEfq<bk, T0>, (%et : T.At(15n, _); Unit{}))

# No variable is typed where none is in scope.
def novar(-bk: S.Book, -g: List<&2, S.Tm>, -i: Nat, -T0: S.Tm, d: S.Typed<bk, g, S.Var{i}, T0>, eg: {g == [] : List<&2, S.Tm>}) -> Empty:
  match d:
    case S.Typed.var{i2, A, at, et, eT}:
      %X.at.nil(g, A, i2, eg, at) : X.IsNone(_)
      Unit{}
    case S.Typed.conv{U0, d2, fit}:
      novar(bk, g, i, U0, d2, eg)
    case S.Typed.ref{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.ann{f1, f2, f3, et}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.let{f1, f2, f3, f4, f5, f6, f7, et}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.typ{f1, f2, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.min{f1, f2, f3, f4, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.all{f1, f2, f3, f4, f5, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.lam{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.ap{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.sig{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.tup{f1, f2, f3, f4, f5, f6, f7, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.prj{f1, f2, f3, f4, f5, f6, f7, f8, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.enu{f1, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.lab{f1, f2, f3, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.mat{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.efq{f1, f2, f3, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.eql{f1, f2, f3, f4, f5, f6, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.rfl{f1, f2, f3, f4, et, eT}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))
    case S.Typed.rwt{f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, et}:
      Empty.absurd(Empty, (%et : T.At(0n, _); Unit{}))

# A term on arguments: its first argument is typed at the domain of a
# function type its function has.
type SA<-bk: S.Book, -q: S.Q, -f: S.Tm, -x: S.Tm> is Data:
  SA{A: S.Tm, B: S.Tm, df: S.Typed<bk, [], f, S.All{q, A, B}>, dx: S.Typed<bk, [], x, A>}

def sa.of(-bk: S.Book, -q: S.Q, -f: S.Tm, -x: S.Tm, -T0: S.Tm, y: GAp<bk, [], q, f, x, T0>) -> SA<bk, q, f, x>:
  match y:
    case GAp{A, B, df, dx, fit}:
      SA{A, B, df, dx}

def sa.in(-bk: S.Book, -q: S.Q, -f: S.Tm, -x: S.Tm, -q2: S.Q, -y: S.Tm, s: SA<bk, q2, S.Ap{q, f, x}, y>) -> SA<bk, q, f, x>:
  match s:
    case SA{A2, B2, df2, dx2}:
      sa.of(bk, q, f, x, S.All{q2, A2, B2}, ap(bk, [], q, f, x, S.All{q2, A2, B2}, df2))

def sarg(-bk: S.Book, xs: List<&2, S.Arg>, -q: S.Q, -f: S.Tm, -x: S.Tm, -T0: S.Tm, d: S.Typed<bk, [], S.spine(xs, S.Ap{q, f, x}), T0>) -> SA<bk, q, f, x>:
  match xs:
    case Nil{}:
      sa.of(bk, q, f, x, T0, ap(bk, [], q, f, x, T0, d))
    case Con{S.Arg{q2, y}, r}:
      sa.in(bk, q, f, x, q2, y, sarg(bk, r, q2, S.Ap{q, f, x}, y, T0, d))

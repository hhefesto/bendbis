import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Check.bend as C
import ../Kernel.bend as Kn
import ./Logic.bend as G
import ./Sound.bend as Snd
import ./Progress.bend as Pg
import ./Walk.bend as Wk
import ./Closed.bend as Cl
import ./Affine.bend as Af
import ./Uses.bend as Us
import ./Keep.bend as K
import ./Erased.bend as Er

# What a book the checker accepts is.

# LAW (sound): a book the checker accepts is well typed. The checker asks
# three things of a book (Bend.bend: check): that its live parts are
# affine, that the rules accept it as it stands, and that the kernel
# accepts it. The third is enough: what the kernel accepts is well typed
# (Sound.bend).
def sound(+bk: S.Book, +ok: {B.check(bk) == True{} : Bool}) -> S.WellTyped(bk):
  Snd.kernel(bk, G.and.r(C.typed(bk), Kn.book(bk), G.and.r(B.aff(bk), Bool.and(C.typed(bk), Kn.book(bk)), ok)))

# LAW (progress): in a book the checker accepts, a closed typed term is a
# value or it steps. The book is well typed (sound) and its bodies are
# affine, which the checker asks first; and of such a book it is a theorem
# of the calculus (Progress.bend).
def aff.same(bk: S.Book) -> {B.aff(bk) == Pg.affs(bk) : Bool}:
  match bk:
    case Nil{}:
      {==}
    case Con{S.Def{A, v}, r}:
      %aff.same(r) : {Bool.and(S.affine(v), B.aff(r)) == Bool.and(S.affine(v), _) : Bool}
      {==}

def progress(+bk: S.Book, +ok: {B.check(bk) == True{} : Bool}, -t: S.Tm, -T0: S.Tm, d: S.Typed<bk, [], t, T0>) -> {Bool.or(S.value(bk, t), Maybe.is_some(&2, S.Tm, S.step(t, False{}, bk))) == True{} : Bool}:
  Pg.progress(bk, sound(bk, ok), (%aff.same(bk) : {_ == True{} : Bool}; G.and.l(B.aff(bk), Bool.and(C.typed(bk), Kn.book(bk)), ok)), t, T0, d)

# LAW (erased): a def of a book the checker accepts answers the same, in
# the same steps, with the dead parts of the book forgotten (all but a
# dead argument that is a variable: S.erase.dead). The book's
# bodies are closed (it is well typed: sound) and affine (the checker asks
# it), and of such a book it is a theorem of the calculus (Erased.bend).

# bk past its first j defs
def dropd(j: Nat, bk: S.Book) -> S.Book:
  match j bk:
    case 0n b:
      b
    case 1n+k Nil{}:
      []
    case 1n+k Con{x, r}:
      dropd(k, r)

def IsNil(l: List<&2, S.Def>) -> Type:
  match l:
    case Nil{}:
      Unit
    case Con{x, r}:
      Empty

def nil.no(-X: Type, -d: S.Def, -r: List<&2, S.Def>, e: {[] == d <> r : List<&2, S.Def>}) -> X:
  Empty.absurd(X, (%e : IsNil(_); Unit{}))

def tl(l: List<&2, S.Def>) -> List<&2, S.Def>:
  match l:
    case Nil{}:
      []
    case Con{x, r}:
      r

def get.drop(j: Nat, bk: S.Book, -d: S.Def, -r: List<&2, S.Def>, e: {dropd(j, bk) == d <> r : List<&2, S.Def>}) -> {List.get(&2, S.Def, bk, j) == Some{d} : Maybe<&2, S.Def>}:
  match j bk:
    case 0n Nil{}:
      nil.no({None{} == Some{d} : Maybe<&2, S.Def>}, d, r, e)
    case 0n Con{x, s}:
      Equal.cong(List<&2, S.Def>, Maybe<&2, S.Def>, l => List.get(&2, S.Def, l, 0n), x <> s, d <> r, e)
    case 1n+k Nil{}:
      nil.no({None{} == Some{d} : Maybe<&2, S.Def>}, d, r, e)
    case 1n+k Con{x, s}:
      get.drop(k, s, d, r, e)

def drop.suc(j: Nat, bk: S.Book, -d: S.Def, -r: List<&2, S.Def>, e: {dropd(j, bk) == d <> r : List<&2, S.Def>}) -> {dropd(1n+j, bk) == r : List<&2, S.Def>}:
  match j bk:
    case 0n Nil{}:
      nil.no({[] == r : List<&2, S.Def>}, d, r, e)
    case 0n Con{x, s}:
      Equal.cong(List<&2, S.Def>, List<&2, S.Def>, l => tl(l), x <> s, d <> r, e)
    case 1n+k Nil{}:
      nil.no({[] == r : List<&2, S.Def>}, d, r, e)
    case 1n+k Con{x, s}:
      drop.suc(k, s, d, r, e)

# the defs from j on are good: each is the book's def at its place
def gb.go(ds: List<&2, S.Def>, +j: Nat, +bk: S.Book, +w: S.WellTyped(bk), +ok: {B.check(bk) == True{} : Bool}, +e: {dropd(j, bk) == ds : List<&2, S.Def>}) -> {K.gbk(ds) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{S.Def{+A, +v}, +r}:
      Us.and.i(K.good(v), K.gbk(r),
        K.g.i(v, Cl.no(v, 0n, Wk.closed.at(bk, bk, w, j, A, v, get.drop(j, bk, S.Def{A, v}, r, e))), Af.affine(bk, ok, j, A, v, get.drop(j, bk, S.Def{A, v}, r, e))),
        gb.go(r, 1n+j, bk, w, ok, drop.suc(j, bk, S.Def{A, v}, r, e)))

def good.book(+bk: S.Book, +ok: {B.check(bk) == True{} : Bool}) -> {K.gbk(bk) == True{} : Bool}:
  gb.go(bk, 0n, bk, sound(bk, ok), ok, {==})

def erased(+bk: S.Book, +ok: {B.check(bk) == True{} : Bool}, +n: Nat, +k: Nat) -> {S.erase.out(S.eval(False{}, n, bk, S.Ref{k})) == S.erase.out(S.eval(False{}, n, S.erase.book(bk), S.Ref{k})) : Maybe<&2, S.Tm>}:
  Er.erased(n, bk, k, good.book(bk, ok))

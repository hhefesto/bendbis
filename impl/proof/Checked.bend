import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Check.bend as C
import ../Kernel.bend as Kn
import ./Logic.bend as G
import ./Sound.bend as Snd
import ./Progress.bend as Pg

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

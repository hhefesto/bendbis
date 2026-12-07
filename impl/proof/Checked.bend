import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Check.bend as C
import ../Kernel.bend as Kn
import ./Logic.bend as G
import ./Sound.bend as Snd

# LAW (sound): a book the checker accepts is well typed. The checker asks
# three things of a book (Bend.bend: check): that its live parts are
# affine, that the rules accept it as it stands, and that the kernel
# accepts it. The third is enough: what the kernel accepts is well typed
# (Sound.bend).
def sound(+bk: S.Book, +ok: {B.check(bk) == True{} : Bool}) -> S.WellTyped(bk):
  Snd.kernel(bk, G.and.r(C.typed(bk), Kn.book(bk), G.and.r(B.aff(bk), Bool.and(C.typed(bk), Kn.book(bk)), ok)))

import Base
import ../../../Spec.bend as S
import ../../Bend.bend as B
import ../../adj/Ex.bend as X

# What the model's meaning, B.core, is at impl/adj/Ex.bend's two programs
# and at their lowerings: computed here by upstream bend, since the kernel
# of --verdict runs out of fuel on the elaborator. impl/test/adj.sh holds
# the output to core.want.

def say(m: Maybe<&2, S.Book>) -> String:
  match m:
    case None{}:
      "no book"
    case Some{bk}:
      "a book of " ++ Nat.show(List.length(&2, S.Def, bk)) ++ " def"

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("two: " ++ say(B.core(X.two.prog())))
    IO.print("two lowered: " ++ say(B.core(B.lower(X.two.prog()))))
    IO.print("kept: " ++ say(B.core(X.kept.prog())))
    IO.print("kept lowered: " ++ say(B.core(B.lower(X.kept.prog()))))

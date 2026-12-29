import Base

def lens(xs: List<String>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{x, t}:
      U32.from_nat(String.length(x)) <> lens(t)

def unused(xs: List<String>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{x, t}:
      (U32.from_nat(String.length(x)) + 1 : U32) <> unused(t)

def used(xs: List<&2, U32>, +n: U32) -> U32:
  match xs:
    case Nil{}:
      n
    case Con{+x, t}:
      used(t, (n + x : U32))

def main() -> IO(Unit):
  do IO<Unit>:
    as : List<String> <- IO.args()
    IO.print(U32.show(used(lens(as), 0)))

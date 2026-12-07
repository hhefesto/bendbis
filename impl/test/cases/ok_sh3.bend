import Base

# the same constructor, its head the same and its tail smaller
def f(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      match t:
        case Nil{}:
          h
        case Con{g, u}:
          f(Con{h, u})

def main() -> Nat:
  f([1n, 2n, 3n])

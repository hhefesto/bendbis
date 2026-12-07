import Base

# the head made a constant where it was matched as that constant: the same; the tail is smaller
def f(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      match h t:
        case 0n Nil{}:
          0n
        case 0n Con{g, u}:
          f(Con{0n, u})
        case 1n+k r:
          0n

def main() -> Nat:
  f([0n, 0n, 3n])

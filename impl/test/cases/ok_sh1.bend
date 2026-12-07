import Base

# the tail was matched as Nil{}: the call is on Nil{}, a part of the list
def f(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      match t:
        case Nil{}:
          f(Nil{})
        case Con{g, u}:
          f(u)

def main() -> Nat:
  f([1n, 2n, 3n])

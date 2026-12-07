import Base

# the erased parameter changes, the plain one shrinks
def g(-A: Type, n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      g(Nat, p)

def main() -> Nat:
  g(Bool, 3n)

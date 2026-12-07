import Base

# in its 0n case it calls itself on 2n
def f(n: Nat) -> Nat:
  match n:
    case 0n:
      f(2n)
    case 1n+p:
      f(p)

def main() -> Nat:
  f(3n)

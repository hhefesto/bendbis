import Base

# in its 1n+p case it calls itself on 0n
def f(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      f(0n)

def main() -> Nat:
  f(3n)

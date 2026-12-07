import Base

def f(n: Nat) -> Nat:
  x = Nat.add(n, 1n)
  match x:
    case 0n:
      0n
    case 1n+p:
      p

def main() -> Nat:
  f(3n)

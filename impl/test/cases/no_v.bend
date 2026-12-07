import Base

def h(a: Nat, b: Nat) -> Nat:
  x = Nat.add(a, 1n)
  match b:
    case 0n:
      x
    case 1n+p:
      Nat.add(x, p)

def main() -> Nat:
  h(1n, 2n)

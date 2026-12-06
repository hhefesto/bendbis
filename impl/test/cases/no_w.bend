import Base

def h(a: Nat, b: Nat) -> Nat:
  match b:
    case 0n:
      a
    case 1n+p:
      match a:
        case 0n:
          p
        case 1n+q:
          Nat.add(q, p)

def k(a: Nat) -> Nat:
  match Nat.add(a, a):
    case 0n:
      0n
    case 1n+p:
      p

def main() -> Nat:
  h(1n, 2n)

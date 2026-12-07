import Base

# q is p: a let binder is its value, so the call is on a smaller part
def f(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      q = p
      f(q)

def main() -> Nat:
  f(3n)

import Base

# q is 1n+p, the parameter as its case has it: the same, not smaller
def f(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      q = 1n+p
      f(q)

def main() -> Nat:
  f(3n)

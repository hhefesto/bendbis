import Base

# no match at all: it calls itself on a written constant
def f(n: Nat) -> Nat:
  f(0n)

def main() -> Nat:
  f(3n)

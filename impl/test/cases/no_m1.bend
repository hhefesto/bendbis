import Base

law even:
  for n: Nat
  Bool

def odd(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      even(p)

def even(n):
  match n:
    case 0n:
      True{}
    case 1n+p:
      odd(p)

# fuel-driven mutual recursion where the helper gets the smaller fuel
law ev:
  for f: Nat
  for n: Nat
  Bool

def od(f: Nat, n: Nat) -> Bool:
  ev(f, Nat.sub(n, 1n))

def ev(f, n):
  match f:
    case 0n:
      True{}
    case 1n+g:
      od(g, n)

def main() -> Bool:
  Bool.and(even(10n), ev(5n, 3n))

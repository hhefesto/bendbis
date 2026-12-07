import Base

def f(dq: Nat & Nat) -> Nat:
  (d, q) = dq
  match q:
    case 0n:
      d
    case 1n+p:
      p

def g(+n: U32) -> U32:
  +d = U32.and(n, 15)
  U32.add(d, d)

def h(+n: U32) -> U32:
  (n + 48 : U32)

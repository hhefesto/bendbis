import Base

def pow2(+n: Nat) -> U32:
  match n:
    case 0n:
      1
    case 1n+p:
      a b = pow2(p) pow2(p)
      (a + b : U32)

def val() -> U32:
  pow2!(3n)

def main() -> IO(Unit):
  IO.print(U32.show(val()))

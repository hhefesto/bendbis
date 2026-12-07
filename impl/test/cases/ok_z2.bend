import Base

def g(+n: Nat) -> U32:
  match n:
    case 0n:
      1
    case 1n+p:
      U32.add(g(p), g(p))

def main() -> IO(Unit):
  IO.print(U32.show(g(4n)))

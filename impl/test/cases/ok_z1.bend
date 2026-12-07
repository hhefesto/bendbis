import Base

def f(x: U32) -> U32:
  a b = U32.add(x, 1) U32.add(2, 3)
  U32.add(a, b)

def main() -> IO(Unit):
  IO.print(U32.show(f(4)))

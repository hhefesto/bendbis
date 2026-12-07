import Base

def val() -> Nat:
  Nat.add!(2n, 3n)

def main() -> IO(Unit):
  IO.print(Nat.show(val()))

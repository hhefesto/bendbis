import Base

def k() -> F32:
  2.5

def main() -> IO(Unit):
  IO.print(F32.show(F32.pi()) ++ " " ++ F32.show(F32.pi) ++ " " ++ F32.show(k()) ++ " " ++ F32.show(k) ++ " " ++ F32.show(F32.add(k(), 1.0)))

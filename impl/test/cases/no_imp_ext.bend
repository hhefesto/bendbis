# an import's path ends in .bend: refused
import Base
import ./imp/a as A

def main() -> IO(Unit):
  IO.print(U32.show(A.one()))

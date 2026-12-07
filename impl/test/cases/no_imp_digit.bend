# a name of an import path starts with a letter or _: refused, though the file is there
import Base
import ./imp/2d/a.bend as A

def main() -> IO(Unit):
  IO.print(U32.show(A.one()))

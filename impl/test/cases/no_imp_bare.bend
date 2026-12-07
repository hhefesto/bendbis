# an import of a file has a name after it: refused
import Base
import ./imp/a.bend

def main() -> IO(Unit):
  IO.print(U32.show(one()))

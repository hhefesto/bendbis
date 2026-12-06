# the file's own name has no dot before .bend: refused, though the file is there
import Base
import ./imp/a.b.bend as A

def main() -> IO(Unit):
  IO.print(U32.show(A.one()))

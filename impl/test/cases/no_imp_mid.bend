# a path goes up only at its head: refused, though it names a file that is there
import Base
import ./imp/../imp/a.bend as A

def main() -> IO(Unit):
  IO.print(U32.show(A.one()))

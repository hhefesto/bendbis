# an import of a file that is not there: refused (bendbis used to stop with the system's error)
import Base
import ./imp/none.bend as A

def main() -> IO(Unit):
  IO.print(U32.show(A.one()))

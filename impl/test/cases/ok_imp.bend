# import paths upstream takes: names with - and _ and digits after the first character, and a path that goes up at its head
import Base
import ./imp/a-b/c_d1.bend as A
import ../cases/imp/a.bend as B

def main() -> IO(Unit):
  IO.print(U32.show(U32.add(A.one(), B.one())))

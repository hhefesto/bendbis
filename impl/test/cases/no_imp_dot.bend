# an import path's names are plain: a directory with a dot in its name is refused (upstream: bend2/bend.ts, book_load), though the file is there
import Base
import ./imp/d.x/a.bend as A

def main() -> IO(Unit):
  IO.print(U32.show(A.one()))

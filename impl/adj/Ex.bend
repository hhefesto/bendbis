import Base
import ../Bend.bend as B
import ./Cat.bend as C

# Two objects of Bendbis that are no upstream program, for Witness.bend.
# Each is an object by computing it: its text reads, and its lowering is
# plain.

# `two` uses the addition: it names F64.from_u32.
def two.text() -> String:
  "import Base\nimport F64\n\ndef two() -> F64.F64:\n  F64.from_u32(2)\n"

def two.prog() -> B.Program:
  B.Program{two.text(), {==}}

def two() -> C.Bb:
  C.Bb{two.prog(), {==}}

# `kept` has the addition's import and names only what it defines.
def kept.text() -> String:
  "import F64\n\ndef f(-A: Type, x: A) -> A:\n  x\n"

def kept.prog() -> B.Program:
  B.Program{kept.text(), {==}}

def kept() -> C.Bb:
  C.Bb{kept.prog(), {==}}

# where the command of Witness.bend's two computed hypotheses is, and the
# directory of the file it links
def home() -> String:
  "/b/impl"

def dir() -> String:
  "/a/src"

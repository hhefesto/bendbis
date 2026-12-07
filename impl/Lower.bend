import Base

# Lowering, on a program's text: a header line `import F64` becomes an
# import of F64's definition in plain Bend, under the name F64, and each
# F64 literal becomes F64.lit(HI, LO), its two words. Nothing else moves.

# a line with nothing after it but spaces is `import F64`
def is.f64(+l: String) -> Bool:
  String.eq(String.trim_end(l), "import F64")

def any.f64(ls: List<&2, String>) -> Bool:
  match ls:
    case Nil{}:
      False{}
    case Con{l, r}:
      Bool.or(is.f64(l), any.f64(r))

# A text is plain: it has no bare `import F64`.
def plain(s: String) -> Bool:
  Bool.not(any.f64(String.lines(s)))

def line(+l: String, +lib: String) -> String:
  Bool.pick(String, is.f64(l), "import " ++ lib ++ " as F64", l)

def lines(ls: List<&2, String>, +lib: String) -> List<&2, String>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{l, r}:
      Con{line(l, lib), lines(r, lib)}

# s lowered, lib the path of F64's definition
def text(s: String, lib: String) -> String:
  String.join(lines(String.lines(s), lib), "\n")

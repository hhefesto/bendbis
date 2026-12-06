import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Lower.bend as L
import ../proof/Notation.bend as N
import ../proof/Logic.bend as K
import ./Cat.bend as C
import ./Square.bend as Q

# Level 1: F and G are functors. Each category is a preorder, so a
# functor is a map of objects that keeps the order (F.map, G.map); it
# keeps identities and composition because an arrow between two programs
# is one arrow. And G is compositional on a file: it is the same map of
# every line (lines.app, lines.nil: a homomorphism of lists of lines),
# and a line that is not `import F64` is left as it is (line.plain,
# lines.plain), so the lowering of a text is fixed by the lowering of its
# parts, and a part with no addition is its own lowering.

# F on arrows
def F.map(u: C.Up, v: C.Up, f: C.Le.u(u, v)) -> C.Le.b(C.F(u), C.F(v)):
  match u v:
    case C.Up{p, pl} C.Up{r, rl}:
      f

# G on arrows
def G.map(b: C.Bb, c: C.Bb, f: C.Le.b(b, c)) -> C.Le.u(C.G(b), C.G(c)):
  C.le.trans(C.M.u(C.G(b)), C.M.b(b), C.M.u(C.G(c)),
    C.le.eq(C.M.u(C.G(b)), C.M.b(b), Q.sq.G(b)),
    C.le.trans(C.M.b(b), C.M.b(c), C.M.u(C.G(c)), f,
      C.le.eq(C.M.b(c), C.M.u(C.G(c)), Equal.sym(Maybe<&2, S.Book>, C.M.u(C.G(c)), C.M.b(c), Q.sq.G(c)))))

# G on a text's lines: of no lines, none
def lines.nil(lib: String) -> {L.lines(Nil{}, lib) == Nil{} : List<&2, String>}:
  {==}

# of two lists of lines one after the other, the two lowerings one after
# the other
def lines.app(xs: List<&2, String>, -ys: List<&2, String>, -lib: String) -> {L.lines(List.append(&2, String, xs, ys), lib) == List.append(&2, String, L.lines(xs, lib), L.lines(ys, lib)) : List<&2, String>}:
  match xs:
    case Nil{}:
      {==}
    case Con{l, r}:
      %lines.app(r, ys, lib) : {Con{L.line(l, lib), L.lines(List.append(&2, String, r, ys), lib)} == Con{L.line(l, lib), _} : List<&2, String>}
      {==}

# a line that is not `import F64` is left as it is
def line.plain(-l: String, -lib: String, h: {L.is.f64(l) == False{} : Bool}) -> {L.line(l, lib) == l : String}:
  %Equal.sym(Bool, L.is.f64(l), False{}, h) : {Bool.pick(String, _, "import " ++ lib ++ " as F64", l) == l : String}
  {==}

def or.l(a: Bool, -b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      {==}

def or.r(a: Bool, -b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == False{} : Bool}, (%e : K.So(_); Unit{}))
    case False{}:
      e

# lines with no `import F64` among them are left as they are
def lines.plain(+ls: List<&2, String>, -lib: String, +h: {L.any.f64(ls) == False{} : Bool}) -> {L.lines(ls, lib) == ls : List<&2, String>}:
  match ls:
    case Nil{}:
      {==}
    case Con{l, r}:
      %lines.plain(r, lib, or.r(L.is.f64(l), L.any.f64(r), h)) : {Con{L.line(l, lib), L.lines(r, lib)} == Con{l, _} : List<&2, String>}
      %line.plain(l, lib, or.l(L.is.f64(l), L.any.f64(r), h)) : {Con{L.line(l, lib), L.lines(r, lib)} == Con{_, L.lines(r, lib)} : List<&2, String>}
      {==}

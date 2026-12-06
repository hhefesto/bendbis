import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Lower.bend as L
import ../Parse.bend as P
import ../Ast.bend as A
import ../Main.bend as M
import ../proof/Logic.bend as K
import ./Cat.bend as C
import ./Fold.bend as F
import ./Ex.bend as X

# The model at two programs with the addition (Ex.bend), each fact by
# computing it. It is not empty where it matters; G is not F's inverse on
# the nose; and the text's lowering and the fold meet at one of them.
# (What B.core is at the two is computed by impl/test/adj/core.bend: the
# kernel of --verdict runs out of fuel on the elaborator.)

# two and kept are no upstream programs
def two.not() -> {B.plain(X.two.prog()) == False{} : Bool}:
  {==}

def kept.not() -> {B.plain(X.kept.prog()) == False{} : Bool}:
  {==}

# two's lowering, as text
def two.low() -> {B.show(B.lower(X.two.prog())) == "import Base\nimport ./impl/lib/F64.bend as F64\n\ndef two() -> F64.F64:\n  F64.from_u32(2)\n" : String}:
  {==}

# F(G(two)) is not two: one is plain, the other is not
def FG.not(e: {C.F(C.G(X.two())) == X.two() : C.Bb}) -> Empty:
  %Equal.cong(C.Bb, Bool, x => B.plain(C.Bb.prog(x)), C.F(C.G(X.two())), X.two(), e) : K.So(_)
  Unit{}

# Fold.bend's two hypotheses, computed for the command at X.home linking
# a file of X.dir: F64's definition is not read as Base's or F64's
# import, and its path is left as it is.
def far() -> {M.imp.kind(F.lib(X.home())) == 2n : Nat}:
  {==}

def abs() -> {M.join(X.dir(), F.lib(X.home())) == F.lib(X.home()) : String}:
  {==}

# The reader takes two's lowered text to two's lowered declarations: the
# lowering of the text (Lower.bend) and the fold (Fold.bend) meet here.
def two.fold() -> {P.parse(L.text(X.two.text(), F.lib(X.home()))) == F.decls(P.parse(X.two.text()), F.lib(X.home())) : List<&2, A.Decl>}:
  {==}

# so the command links one list of files for two and for its lowering
def two.link() -> {M.imps(P.parse(L.text(X.two.text(), F.lib(X.home()))), X.dir(), X.home()) == M.imps(P.parse(X.two.text()), X.dir(), X.home()) : List<&2, M.Imp>}:
  %Equal.sym(List<&2, A.Decl>, P.parse(L.text(X.two.text(), F.lib(X.home()))), F.decls(P.parse(X.two.text()), F.lib(X.home())), two.fold()) : {M.imps(_, X.dir(), X.home()) == M.imps(P.parse(X.two.text()), X.dir(), X.home()) : List<&2, M.Imp>}
  F.link(P.parse(X.two.text()), X.dir(), X.home(), far(), abs())

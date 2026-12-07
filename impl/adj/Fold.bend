import Base
import ../Ast.bend as A
import ../Main.bend as M
import ../proof/Logic.bend as K

# Level 1 on syntax: G is a fold over a file's declarations. It is the
# identity on every form upstream has, and takes the one form upstream
# lacks, the import the command reads as F64's (M.imp.kind: 1n), to the
# import of F64's definition in plain Bend under the name F64. Proved
# here, of the command's own linker (M.imps): a file's declarations and
# their lowering link the same files under the same names (link), so the
# command gives a program with the addition the files it gives its
# lowering. The lowering is a homomorphism of lists of declarations
# (decls.nil, decls.app), it is idempotent (decls.idem), and it leaves
# declarations with no addition as they are (decls.plain).
#
# Two things about the place of F64's definition are hypotheses, since
# they are facts of strings no proof here computes for every home: it is
# not itself read as Base's or F64's import (far), and it is a path the
# linker leaves as it is from any directory (abs). Witness.bend computes
# both at one home.
#
# Not proved: that the reader takes a lowered text (Lower.bend, on lines)
# to these lowered declarations. Witness.bend computes it for one file;
# impl/test/adj.sh measures the two ends on files.

# where F64's definition is, for the command at home
def lib(home: String) -> String:
  home ++ "/lib/F64.bend"

def imp.low(k: Nat, lib: String, p: String, as: String) -> A.Decl:
  match k:
    case 0n:
      A.DImp{p, as}
    case 1n+0n:
      A.DImp{lib, "F64"}
    case 1n+1n+j:
      A.DImp{p, as}

# G on a declaration
def decl(d: A.Decl, lib: String) -> A.Decl:
  match d:
    case A.DImp{+p, as}:
      imp.low(M.imp.kind(p), lib, p, as)
    case A.DTyp{n, ps, k, cs}:
      A.DTyp{n, ps, k, cs}
    case A.DDef{n, u, ps, t, b}:
      A.DDef{n, u, ps, t, b}
    case A.DLaw{n, t}:
      A.DLaw{n, t}
    case A.DErr{m}:
      A.DErr{m}

# G on a file's declarations
def decls(ds: List<&2, A.Decl>, +lib: String) -> List<&2, A.Decl>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, r}:
      Con{decl(d, lib), decls(r, lib)}

# a declaration has no addition: it is not the import read as F64's
def plain.k(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+0n:
      False{}
    case 1n+1n+j:
      True{}

def plain.d(d: A.Decl) -> Bool:
  match d:
    case A.DImp{p, as}:
      plain.k(M.imp.kind(p))
    case A.DTyp{n, ps, k, cs}:
      True{}
    case A.DDef{n, u, ps, t, b}:
      True{}
    case A.DLaw{n, t}:
      True{}
    case A.DErr{m}:
      True{}

def plain(ds: List<&2, A.Decl>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, r}:
      Bool.and(plain.d(d), plain(r))

# The homomorphism
# ----------------

def decls.nil(-lib: String) -> {decls(Nil{}, lib) == Nil{} : List<&2, A.Decl>}:
  {==}

def decls.app(xs: List<&2, A.Decl>, -ys: List<&2, A.Decl>, -lib: String) -> {decls(List.append(&2, A.Decl, xs, ys), lib) == List.append(&2, A.Decl, decls(xs, lib), decls(ys, lib)) : List<&2, A.Decl>}:
  match xs:
    case Nil{}:
      {==}
    case Con{d, r}:
      %decls.app(r, ys, lib) : {Con{decl(d, lib), decls(List.append(&2, A.Decl, r, ys), lib)} == Con{decl(d, lib), _} : List<&2, A.Decl>}
      {==}

# No addition, no change
# ----------------------

def low.plain(k: Nat, -lib: String, -p: String, -as: String, h: {plain.k(k) == True{} : Bool}) -> {imp.low(k, lib, p, as) == A.DImp{p, as} : A.Decl}:
  match k:
    case 0n:
      {==}
    case 1n+0n:
      Empty.absurd({A.DImp{lib, "F64"} == A.DImp{p, as} : A.Decl}, (%h : K.So(Bool.not(_)); Unit{}))
    case 1n+1n+j:
      {==}

def decl.plain(d: A.Decl, -lib: String, h: {plain.d(d) == True{} : Bool}) -> {decl(d, lib) == d : A.Decl}:
  match d:
    case A.DImp{p, as}:
      low.plain(M.imp.kind(p), lib, p, as, h)
    case A.DTyp{n, ps, k, cs}:
      {==}
    case A.DDef{n, u, ps, t, b}:
      {==}
    case A.DLaw{n, t}:
      {==}
    case A.DErr{m}:
      {==}

def decls.plain(+ds: List<&2, A.Decl>, -lib: String, +h: {plain(ds) == True{} : Bool}) -> {decls(ds, lib) == ds : List<&2, A.Decl>}:
  match ds:
    case Nil{}:
      {==}
    case Con{d, r}:
      %decls.plain(r, lib, K.and.r(plain.d(d), plain(r), h)) : {Con{decl(d, lib), decls(r, lib)} == Con{d, _} : List<&2, A.Decl>}
      %decl.plain(d, lib, K.and.l(plain.d(d), plain(r), h)) : {Con{decl(d, lib), decls(r, lib)} == Con{_, decls(r, lib)} : List<&2, A.Decl>}
      {==}

# Lowering twice is lowering once, and a lowering has no addition
# ---------------------------------------------------------------

def low.idem(k: Nat, -lb: String, -p: String, -as: String, ek: {M.imp.kind(p) == k : Nat}, far: {M.imp.kind(lb) == 2n : Nat}) -> {decl(imp.low(k, lb, p, as), lb) == imp.low(k, lb, p, as) : A.Decl}:
  match k:
    case 0n:
      %Equal.sym(Nat, M.imp.kind(p), 0n, ek) : {imp.low(_, lb, p, as) == A.DImp{p, as} : A.Decl}
      {==}
    case 1n+0n:
      %Equal.sym(Nat, M.imp.kind(lb), 2n, far) : {imp.low(_, lb, lb, "F64") == A.DImp{lb, "F64"} : A.Decl}
      {==}
    case 1n+1n+j:
      %Equal.sym(Nat, M.imp.kind(p), 1n+1n+j, ek) : {imp.low(_, lb, p, as) == A.DImp{p, as} : A.Decl}
      {==}

def decl.idem(d: A.Decl, -lb: String, far: {M.imp.kind(lb) == 2n : Nat}) -> {decl(decl(d, lb), lb) == decl(d, lb) : A.Decl}:
  match d:
    case A.DImp{p, as}:
      low.idem(M.imp.kind(p), lb, p, as, {==}, far)
    case A.DTyp{n, ps, k, cs}:
      {==}
    case A.DDef{n, u, ps, t, b}:
      {==}
    case A.DLaw{n, t}:
      {==}
    case A.DErr{m}:
      {==}

def decls.idem(ds: List<&2, A.Decl>, -lb: String, +far: {M.imp.kind(lb) == 2n : Nat}) -> {decls(decls(ds, lb), lb) == decls(ds, lb) : List<&2, A.Decl>}:
  match ds:
    case Nil{}:
      {==}
    case Con{d, r}:
      %decls.idem(r, lb, far) : {Con{decl(decl(d, lb), lb), decls(decls(r, lb), lb)} == Con{decl(d, lb), _} : List<&2, A.Decl>}
      %decl.idem(d, lb, far) : {Con{decl(decl(d, lb), lb), decls(decls(r, lb), lb)} == Con{_, decls(decls(r, lb), lb)} : List<&2, A.Decl>}
      {==}

def low.out(k: Nat, -lb: String, -p: String, -as: String, ek: {M.imp.kind(p) == k : Nat}, far: {M.imp.kind(lb) == 2n : Nat}) -> {plain.d(imp.low(k, lb, p, as)) == True{} : Bool}:
  match k:
    case 0n:
      %Equal.sym(Nat, M.imp.kind(p), 0n, ek) : {plain.k(_) == True{} : Bool}
      {==}
    case 1n+0n:
      %Equal.sym(Nat, M.imp.kind(lb), 2n, far) : {plain.k(_) == True{} : Bool}
      {==}
    case 1n+1n+j:
      %Equal.sym(Nat, M.imp.kind(p), 1n+1n+j, ek) : {plain.k(_) == True{} : Bool}
      {==}

def decl.out(d: A.Decl, -lb: String, far: {M.imp.kind(lb) == 2n : Nat}) -> {plain.d(decl(d, lb)) == True{} : Bool}:
  match d:
    case A.DImp{p, as}:
      low.out(M.imp.kind(p), lb, p, as, {==}, far)
    case A.DTyp{n, ps, k, cs}:
      {==}
    case A.DDef{n, u, ps, t, b}:
      {==}
    case A.DLaw{n, t}:
      {==}
    case A.DErr{m}:
      {==}

# G's declarations are upstream's: every one is plain
def decls.out(ds: List<&2, A.Decl>, -lb: String, +far: {M.imp.kind(lb) == 2n : Nat}) -> {plain(decls(ds, lb)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{d, r}:
      %Equal.sym(Bool, plain.d(decl(d, lb)), True{}, decl.out(d, lb, far)) : {Bool.and(_, plain(decls(r, lb))) == True{} : Bool}
      decls.out(r, lb, far)

# The square at the linker
# ------------------------

def link.k(k: Nat, -p: String, -as: String, -d: String, -home: String, -x: List<&2, A.Decl>, -y: List<&2, A.Decl>,
    ek: {M.imp.kind(p) == k : Nat},
    er: {M.imps(x, d, home) == M.imps(y, d, home) : List<&2, M.Imp>},
    far: {M.imp.kind(lib(home)) == 2n : Nat},
    abs: {M.join(d, lib(home)) == lib(home) : String}) -> {M.imps(Con{imp.low(k, lib(home), p, as), x}, d, home) == List.append(&2, M.Imp, M.imp.mk(k, p, as, d, home), M.imps(y, d, home)) : List<&2, M.Imp>}:
  match k:
    case 0n:
      %Equal.sym(Nat, M.imp.kind(p), 0n, ek) : {List.append(&2, M.Imp, M.imp.mk(_, p, as, d, home), M.imps(x, d, home)) == M.imps(y, d, home) : List<&2, M.Imp>}
      er
    case 1n+0n:
      %Equal.sym(Nat, M.imp.kind(lib(home)), 2n, far) : {List.append(&2, M.Imp, M.imp.mk(_, lib(home), "F64", d, home), M.imps(x, d, home)) == Con{M.Imp{lib(home), "F64"}, M.imps(y, d, home)} : List<&2, M.Imp>}
      %Equal.sym(String, M.join(d, lib(home)), lib(home), abs) : {Con{M.Imp{_, "F64"}, M.imps(x, d, home)} == Con{M.Imp{lib(home), "F64"}, M.imps(y, d, home)} : List<&2, M.Imp>}
      %er : {Con{M.Imp{lib(home), "F64"}, M.imps(x, d, home)} == Con{M.Imp{lib(home), "F64"}, _} : List<&2, M.Imp>}
      {==}
    case 1n+1n+j:
      %Equal.sym(Nat, M.imp.kind(p), 1n+1n+j, ek) : {List.append(&2, M.Imp, M.imp.mk(_, p, as, d, home), M.imps(x, d, home)) == Con{M.Imp{M.join(d, p), as}, M.imps(y, d, home)} : List<&2, M.Imp>}
      %er : {Con{M.Imp{M.join(d, p), as}, M.imps(x, d, home)} == Con{M.Imp{M.join(d, p), as}, _} : List<&2, M.Imp>}
      {==}

# The command links, for a file's declarations lowered, the files it
# links for the declarations themselves, under the same names.
def link(ds: List<&2, A.Decl>, -d: String, -home: String,
    +far: {M.imp.kind(lib(home)) == 2n : Nat},
    +abs: {M.join(d, lib(home)) == lib(home) : String}) -> {M.imps(decls(ds, lib(home)), d, home) == M.imps(ds, d, home) : List<&2, M.Imp>}:
  match ds:
    case Nil{}:
      {==}
    case Con{A.DImp{p, as}, r}:
      link.k(M.imp.kind(p), p, as, d, home, decls(r, lib(home)), r, {==}, link(r, d, home, far, abs), far, abs)
    case Con{A.DTyp{n, ps, k, cs}, r}:
      link(r, d, home, far, abs)
    case Con{A.DDef{n, u, ps, t, b}, r}:
      link(r, d, home, far, abs)
    case Con{A.DLaw{n, t}, r}:
      link(r, d, home, far, abs)
    case Con{A.DErr{m}, r}:
      link(r, d, home, far, abs)

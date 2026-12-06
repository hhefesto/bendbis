# Bend and bendbis, as two categories and an adjunction between them.
#
# These are the implementer's claims, not the human's laws (../../LAWS.bend):
# what the lowering of impl/Bend.bend is, said the way cata said what its
# translation is. Cat.bend has the words:
#
#   C.Up, C.Bb     the objects of Bend (upstream's programs: no addition)
#                  and of Bendbis (programs whose lowering has none).
#   C.M.u, C.M.b   what a program means: its book, B.core.
#   C.Le.u, C.Le.b the arrows: p below q when q is the book p is, wherever
#                  p is one.
#   C.F            Bend -> Bendbis, the inclusion.
#   C.G            Bendbis -> Bend, the lowering, B.lower.
#   C.verdict, C.answer   the checker's verdict and a def's answer in a
#                  lane (one core, every core, the GPU), read off a book.
#
# and Fold.bend the lowering as a fold over a file's declarations (D.decl,
# D.decls, D.plain), beside the command's linker (M.imps). Ex.bend has two
# programs with the addition.
#
# PROOF.bend proves every one: `bend impl/adj/PROOF.bend --verdict`.
#
# What they are about is the model: impl/Bend.bend's functions, whose
# B.core is for one self-contained file (impl/test/adj/core.bend computes
# it at Ex.bend's two programs: none for the one that names what
# another file defines). That upstream's
# command and bendbis's say the same of a file and of its lowering is
# measured: impl/test/adj.sh.

import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Lower.bend as L
import ../Parse.bend as P
import ../Ast.bend as A
import ../Main.bend as M
import ./Cat.bend as C
import ./Fold.bend as D
import ./Ex.bend as X

# 0. The categories
# -----------------

# LAW (id): every meaning is below itself.
law id:
  for -a: Maybe<&2, S.Book>
  C.Le(a, a)

# LAW (comp): below is transitive.
law comp:
  for -a: Maybe<&2, S.Book>
  for -b: Maybe<&2, S.Book>
  for -c: Maybe<&2, S.Book>
  for f: C.Le(a, b)
  for g: C.Le(b, c)
  C.Le(a, c)

# 1. The functors
# ---------------

# LAW (F map): F keeps arrows.
law F.map:
  for u: C.Up
  for v: C.Up
  for f: C.Le.u(u, v)
  C.Le.b(C.F(u), C.F(v))

# LAW (G map): G keeps arrows.
law G.map:
  for b: C.Bb
  for c: C.Bb
  for f: C.Le.b(b, c)
  C.Le.u(C.G(b), C.G(c))

# LAW (lines app): the lowering of a text's lines is the lowering of each:
# of two lists one after the other, the two lowerings one after the other.
law lines.app:
  for xs: List<&2, String>
  for -ys: List<&2, String>
  for -lib: String
  {L.lines(List.append(&2, String, xs, ys), lib) == List.append(&2, String, L.lines(xs, lib), L.lines(ys, lib)) : List<&2, String>}

# LAW (lines plain): lines with no `import F64` among them are left as
# they are.
law lines.plain:
  for +ls: List<&2, String>
  for -lib: String
  for +h: {L.any.f64(ls) == False{} : Bool}
  {L.lines(ls, lib) == ls : List<&2, String>}

# LAW (fold app): the lowering of declarations is the lowering of each.
law fold.app:
  for xs: List<&2, A.Decl>
  for -ys: List<&2, A.Decl>
  for -lib: String
  {D.decls(List.append(&2, A.Decl, xs, ys), lib) == List.append(&2, A.Decl, D.decls(xs, lib), D.decls(ys, lib)) : List<&2, A.Decl>}

# LAW (fold plain): declarations with no addition are left as they are.
law fold.plain:
  for +ds: List<&2, A.Decl>
  for -lib: String
  for +h: {D.plain(ds) == True{} : Bool}
  {D.decls(ds, lib) == ds : List<&2, A.Decl>}

# LAW (fold idem): lowering declarations twice is lowering them once,
# where F64's definition is not itself read as Base's or F64's import.
law fold.idem:
  for ds: List<&2, A.Decl>
  for -lib: String
  for +far: {M.imp.kind(lib) == 2n : Nat}
  {D.decls(D.decls(ds, lib), lib) == D.decls(ds, lib) : List<&2, A.Decl>}

# LAW (fold out): lowered declarations have no addition.
law fold.out:
  for ds: List<&2, A.Decl>
  for -lib: String
  for +far: {M.imp.kind(lib) == 2n : Nat}
  {D.plain(D.decls(ds, lib)) == True{} : Bool}

# LAW (fold link): the command links, for a file's declarations lowered,
# the files it links for the declarations themselves, under the same
# names; where F64's definition is not read as Base's or F64's import and
# its path is one the linker leaves as it is.
law fold.link:
  for ds: List<&2, A.Decl>
  for -d: String
  for -home: String
  for +far: {M.imp.kind(D.lib(home)) == 2n : Nat}
  for +abs: {M.join(d, D.lib(home)) == D.lib(home) : String}
  {M.imps(D.decls(ds, D.lib(home)), d, home) == M.imps(ds, d, home) : List<&2, M.Imp>}

# 2. The squares: a homomorphism of meanings
# ------------------------------------------

# LAW (sq F): what F(p) means in Bendbis is what p means in Bend.
law sq.F:
  for u: C.Up
  {C.M.b(C.F(u)) == C.M.u(u) : Maybe<&2, S.Book>}

# LAW (sq G): what G(q) means in Bend is what q means in Bendbis.
law sq.G:
  for b: C.Bb
  {C.M.u(C.G(b)) == C.M.b(b) : Maybe<&2, S.Book>}

# LAW (sq verdict): so the checker says of each what it says of the other.
law sq.F.verdict:
  for u: C.Up
  {C.verdict(C.M.b(C.F(u))) == C.verdict(C.M.u(u)) : Maybe<&2, Bool>}

law sq.G.verdict:
  for b: C.Bb
  {C.verdict(C.M.u(C.G(b))) == C.verdict(C.M.b(b)) : Maybe<&2, Bool>}

# LAW (sq answer): and every def answers the same, in every lane, at
# every fuel.
law sq.F.answer:
  for u: C.Up
  for l: Nat
  for n: Nat
  for k: Nat
  {C.answer(l, n, k, C.M.b(C.F(u))) == C.answer(l, n, k, C.M.u(u)) : Maybe<&2, S.Tm>}

law sq.G.answer:
  for b: C.Bb
  for l: Nat
  for n: Nat
  for k: Nat
  {C.answer(l, n, k, C.M.u(C.G(b))) == C.answer(l, n, k, C.M.b(b)) : Maybe<&2, S.Tm>}

# 3. The way back
# ---------------

# LAW (back GF): lowering an upstream program gives it back.
law back.GF:
  for u: C.Up
  {C.G(C.F(u)) == u : C.Up}

# LAW (back FG prog): F(G(q)) is q's lowering,
law back.FG.prog:
  for b: C.Bb
  {C.Bb.prog(C.F(C.G(b))) == B.lower(C.Bb.prog(b)) : B.Program}

# LAW (back FG): which means what q means,
law back.FG:
  for +b: C.Bb
  {C.M.b(C.F(C.G(b))) == C.M.b(b) : Maybe<&2, S.Book>}

# LAW (FG not): and is not always q.
law FG.not:
  for e: {C.F(C.G(X.two())) == X.two() : C.Bb}
  Empty

# LAW (F inj): F is one to one.
law F.inj:
  for u: C.Up
  for v: C.Up
  for e: {C.F(u) == C.F(v) : C.Bb}
  {u == v : C.Up}

# LAW (G onto): G is onto.
law G.onto:
  for +u: C.Up
  exs b: C.Bb
  {C.G(b) == u : C.Up}

# LAW (out): a program outside Bendbis's objects is one lowering leaves
# as it is.
law out:
  for +p: B.Program
  for h: {B.plain(B.lower(p)) == False{} : Bool}
  {B.lower(p) == p : B.Program}

# 4. The adjunction
# -----------------

# LAW (F -| G): an arrow from F(p) to q is an arrow from p to G(q).
law FG.l:
  for +u: C.Up
  for +b: C.Bb
  for f: C.Le.b(C.F(u), b)
  C.Le.u(u, C.G(b))

law FG.r:
  for +u: C.Up
  for +b: C.Bb
  for g: C.Le.u(u, C.G(b))
  C.Le.b(C.F(u), b)

# LAW (G -| F): an arrow from G(q) to p is an arrow from q to F(p).
law GF.l:
  for +b: C.Bb
  for +u: C.Up
  for f: C.Le.u(C.G(b), u)
  C.Le.b(b, C.F(u))

law GF.r:
  for +b: C.Bb
  for +u: C.Up
  for g: C.Le.b(b, C.F(u))
  C.Le.u(C.G(b), u)

# LAW (unit, counit): of F -| G, and their inverses.
law unit:
  for +u: C.Up
  C.Le.u(u, C.G(C.F(u)))

law counit:
  for +b: C.Bb
  C.Le.b(C.F(C.G(b)), b)

law unit.inv:
  for +u: C.Up
  C.Le.u(C.G(C.F(u)), u)

law counit.inv:
  for +b: C.Bb
  C.Le.b(b, C.F(C.G(b)))

# LAW (triangles): G(F(G(q))) is G(q), and F(G(F(p))) is F(p).
law tri.G:
  for b: C.Bb
  {C.G(C.F(C.G(b))) == C.G(b) : C.Up}

law tri.F:
  for u: C.Up
  {C.F(C.G(C.F(u))) == C.F(u) : C.Bb}

# 5. The model at two programs
# ----------------------------

# LAW (far, abs): fold link's two hypotheses hold for the command at
# X.home linking a file of X.dir.
law far:
  {M.imp.kind(D.lib(X.home())) == 2n : Nat}

law abs:
  {M.join(X.dir(), D.lib(X.home())) == D.lib(X.home()) : String}

# LAW (two fold): the reader takes two's lowered text to two's lowered
# declarations.
law two.fold:
  {P.parse(L.text(X.two.text(), D.lib(X.home()))) == D.decls(P.parse(X.two.text()), D.lib(X.home())) : List<&2, A.Decl>}

# LAW (two link): so the command links one list of files for two and for
# its lowering.
law two.link:
  {M.imps(P.parse(L.text(X.two.text(), D.lib(X.home()))), X.dir(), X.home()) == M.imps(P.parse(X.two.text()), X.dir(), X.home()) : List<&2, M.Imp>}

import Base
import ./LAWS.bend as A
import ./Cat.bend as C
import ./Functor.bend as Functor
import ./Fold.bend as Fold
import ./Square.bend as Square
import ./Back.bend as Back
import ./Adj.bend as Adj
import ./Witness.bend as Witness

# The proofs of impl/adj/LAWS.bend. Each is one line: its lemmas are in
# this directory's modules, a level each, each checked on its own
# (impl/adj/check.sh runs them at once).

def A.id(a):
  C.le.refl(a)

def A.comp(a, b, c, f, g):
  C.le.trans(a, b, c, f, g)

def A.F.map(u, v, f):
  Functor.F.map(u, v, f)

def A.G.map(b, c, f):
  Functor.G.map(b, c, f)

def A.lines.app(xs, ys, lib):
  Functor.lines.app(xs, ys, lib)

def A.lines.plain(ls, lib, h):
  Functor.lines.plain(ls, lib, h)

def A.fold.app(xs, ys, lib):
  Fold.decls.app(xs, ys, lib)

def A.fold.plain(ds, lib, h):
  Fold.decls.plain(ds, lib, h)

def A.fold.idem(ds, lib, far):
  Fold.decls.idem(ds, lib, far)

def A.fold.out(ds, lib, far):
  Fold.decls.out(ds, lib, far)

def A.fold.link(ds, d, home, far, abs):
  Fold.link(ds, d, home, far, abs)

def A.sq.F(u):
  Square.sq.F(u)

def A.sq.G(b):
  Square.sq.G(b)

def A.sq.F.verdict(u):
  Square.sq.F.verdict(u)

def A.sq.G.verdict(b):
  Square.sq.G.verdict(b)

def A.sq.F.answer(u, l, n, k):
  Square.sq.F.answer(u, l, n, k)

def A.sq.G.answer(b, l, n, k):
  Square.sq.G.answer(b, l, n, k)

def A.back.GF(u):
  Back.back.GF(u)

def A.back.FG.prog(b):
  Back.back.FG.prog(b)

def A.back.FG(b):
  Back.back.FG(b)

def A.FG.not(e):
  Witness.FG.not(e)

def A.F.inj(u, v, e):
  Back.F.inj(u, v, e)

def A.G.onto(u):
  Back.G.onto(u)

def A.out(p, h):
  Back.out(p, h)

def A.FG.l(u, b, f):
  Adj.FG.l(u, b, f)

def A.FG.r(u, b, g):
  Adj.FG.r(u, b, g)

def A.GF.l(b, u, f):
  Adj.GF.l(b, u, f)

def A.GF.r(b, u, g):
  Adj.GF.r(b, u, g)

def A.unit(u):
  Adj.unit(u)

def A.counit(b):
  Adj.counit(b)

def A.unit.inv(u):
  Adj.unit.inv(u)

def A.counit.inv(b):
  Adj.counit.inv(b)

def A.tri.G(b):
  Adj.tri.G(b)

def A.tri.F(u):
  Adj.tri.F(u)

def A.far():
  Witness.far()

def A.abs():
  Witness.abs()

def A.two.fold():
  Witness.two.fold()

def A.two.link():
  Witness.two.link()

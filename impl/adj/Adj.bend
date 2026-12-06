import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ./Cat.bend as C
import ./Square.bend as Q
import ./Back.bend as K

# Level 4, the adjunction. F is left adjoint to G: an arrow from F(p) to q
# in Bendbis is an arrow from p to G(q) in Bend, each way (FG.l, FG.r).
# Its unit p -> G(F(p)) is the identity (level 3), its counit F(G(q)) -> q
# says q's lowering means no more than q. Both have inverses, so G is
# left adjoint to F as well (GF.l, GF.r) and the two categories are
# equivalent: an addition changes how a program is written and what a run
# of it costs, not what it means. The triangles are equalities of
# objects: G(F(G(q))) is G(q), lowering twice is lowering once, and
# F(G(F(p))) is F(p).

def up(+u: C.Up) -> C.Le(C.M.u(u), C.M.b(C.F(u))):
  C.le.eq(C.M.u(u), C.M.b(C.F(u)), Equal.sym(Maybe<&2, S.Book>, C.M.b(C.F(u)), C.M.u(u), Q.sq.F(u)))

def dn(+u: C.Up) -> C.Le(C.M.b(C.F(u)), C.M.u(u)):
  C.le.eq(C.M.b(C.F(u)), C.M.u(u), Q.sq.F(u))

def lo(+b: C.Bb) -> C.Le(C.M.u(C.G(b)), C.M.b(b)):
  C.le.eq(C.M.u(C.G(b)), C.M.b(b), Q.sq.G(b))

def hi(+b: C.Bb) -> C.Le(C.M.b(b), C.M.u(C.G(b))):
  C.le.eq(C.M.b(b), C.M.u(C.G(b)), Equal.sym(Maybe<&2, S.Book>, C.M.u(C.G(b)), C.M.b(b), Q.sq.G(b)))

# F -| G
def FG.l(+u: C.Up, +b: C.Bb, f: C.Le.b(C.F(u), b)) -> C.Le.u(u, C.G(b)):
  C.le.trans(C.M.u(u), C.M.b(C.F(u)), C.M.u(C.G(b)), up(u),
    C.le.trans(C.M.b(C.F(u)), C.M.b(b), C.M.u(C.G(b)), f, hi(b)))

def FG.r(+u: C.Up, +b: C.Bb, g: C.Le.u(u, C.G(b))) -> C.Le.b(C.F(u), b):
  C.le.trans(C.M.b(C.F(u)), C.M.u(u), C.M.b(b), dn(u),
    C.le.trans(C.M.u(u), C.M.u(C.G(b)), C.M.b(b), g, lo(b)))

# G -| F
def GF.l(+b: C.Bb, +u: C.Up, f: C.Le.u(C.G(b), u)) -> C.Le.b(b, C.F(u)):
  C.le.trans(C.M.b(b), C.M.u(C.G(b)), C.M.b(C.F(u)), hi(b),
    C.le.trans(C.M.u(C.G(b)), C.M.u(u), C.M.b(C.F(u)), f, up(u)))

def GF.r(+b: C.Bb, +u: C.Up, g: C.Le.b(b, C.F(u))) -> C.Le.u(C.G(b), u):
  C.le.trans(C.M.u(C.G(b)), C.M.b(b), C.M.u(u), lo(b),
    C.le.trans(C.M.b(b), C.M.b(C.F(u)), C.M.u(u), g, dn(u)))

# the unit and the counit of F -| G
def unit(+u: C.Up) -> C.Le.u(u, C.G(C.F(u))):
  FG.l(u, C.F(u), C.le.refl(C.M.b(C.F(u))))

def counit(+b: C.Bb) -> C.Le.b(C.F(C.G(b)), b):
  FG.r(C.G(b), b, C.le.refl(C.M.u(C.G(b))))

# their inverses: the unit and the counit of G -| F
def unit.inv(+u: C.Up) -> C.Le.u(C.G(C.F(u)), u):
  GF.r(C.F(u), u, C.le.refl(C.M.b(C.F(u))))

def counit.inv(+b: C.Bb) -> C.Le.b(b, C.F(C.G(b))):
  GF.l(b, C.G(b), C.le.refl(C.M.u(C.G(b))))

# the triangles
def tri.G(b: C.Bb) -> {C.G(C.F(C.G(b))) == C.G(b) : C.Up}:
  K.back.GF(C.G(b))

def tri.F(u: C.Up) -> {C.F(C.G(C.F(u))) == C.F(u) : C.Bb}:
  Equal.cong(C.Up, C.Bb, x => C.F(x), C.G(C.F(u)), u, K.back.GF(u))

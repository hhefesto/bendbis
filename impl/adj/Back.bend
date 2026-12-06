import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Lower.bend as L
import ../proof/Notation.bend as N
import ../proof/Logic.bend as K
import ./Cat.bend as C
import ./Square.bend as Q

# Level 3, the way back: G inverts F. Lowering an upstream program gives
# it back, the same object of Bend (back.GF: on the nose, its text and
# its proof of being plain). The other way round is not the identity:
# F(G(q)) is q's lowering, another text (back.FG.prog), which means what
# q means (back.FG). So F is one to one, Bend sits in Bendbis as the
# programs lowering leaves alone, and G is onto it.

# two objects of Bend are one when their programs are: a Bool has one
# proof of being True
def up.eq.go(+p1: B.Program, -p2: B.Program, e: {p1 == p2 : B.Program}, +h1: {B.plain(p1) == True{} : Bool}) -> @h2: {B.plain(p2) == True{} : Bool} -> {C.Up{p1, h1} == C.Up{p2, h2} : C.Up}:
  %e : (@h2: {B.plain(_) == True{} : Bool} -> {C.Up{p1, h1} == C.Up{_, h2} : C.Up})
  +h2 => Equal.cong({B.plain(p1) == True{} : Bool}, C.Up, x => C.Up{p1, x}, h1, h2, K.uip(B.plain(p1), h1, h2))

def up.eq(+p1: B.Program, -p2: B.Program, e: {p1 == p2 : B.Program}, +h1: {B.plain(p1) == True{} : Bool}, h2: {B.plain(p2) == True{} : Bool}) -> {C.Up{p1, h1} == C.Up{p2, h2} : C.Up}:
  up.eq.go(p1, p2, e, h1, h2)

# G(F(p)) is p
def back.GF(u: C.Up) -> {C.G(C.F(u)) == u : C.Up}:
  match u:
    case C.Up{+p, +pl}:
      up.eq(B.lower(p), p, N.lower_plain(p, pl), C.F.lo(p, pl), pl)

# F(G(q)) is q's lowering
def back.FG.prog(b: C.Bb) -> {C.Bb.prog(C.F(C.G(b))) == B.lower(C.Bb.prog(b)) : B.Program}:
  match b:
    case C.Bb{q, lo}:
      {==}

# and means what q means
def back.FG(+b: C.Bb) -> {C.M.b(C.F(C.G(b))) == C.M.b(b) : Maybe<&2, S.Book>}:
  Equal.trans(Maybe<&2, S.Book>, C.M.b(C.F(C.G(b))), C.M.u(C.G(b)), C.M.b(b), Q.sq.F(C.G(b)), Q.sq.G(b))

# F is one to one: two upstream programs that are one bendbis program are
# one upstream program
def F.inj(u: C.Up, v: C.Up, e: {C.F(u) == C.F(v) : C.Bb}) -> {u == v : C.Up}:
  Equal.trans(C.Up, u, C.G(C.F(u)), v, Equal.sym(C.Up, C.G(C.F(u)), u, back.GF(u)),
    Equal.trans(C.Up, C.G(C.F(u)), C.G(C.F(v)), v, Equal.cong(C.Bb, C.Up, x => C.G(x), C.F(u), C.F(v), e), back.GF(v)))

# G is onto: every upstream program is the lowering of one of bendbis's
def G.onto(+u: C.Up) -> &b: C.Bb -> {C.G(b) == u : C.Up}:
  (C.F(u), back.GF(u))

# A program outside Bendbis's objects is one lowering leaves as it is.
def out.ok(c: Bool, +p: B.Program, +q: B.Program, ec: {B.plain(q) == c : Bool}, h: {B.plain(B.lower.ok(c, p, q)) == False{} : Bool}) -> {B.lower.ok(c, p, q) == p : B.Program}:
  match c:
    case True{}:
      Empty.absurd({q == p : B.Program}, (%Equal.trans(Bool, True{}, B.plain(q), False{}, Equal.sym(Bool, B.plain(q), True{}, ec), h) : K.So(_); Unit{}))
    case False{}:
      {==}

def out.to(+p: B.Program, r: Maybe<&2, B.Program>, h: {B.plain(B.lower.to(p, r)) == False{} : Bool}) -> {B.lower.to(p, r) == p : B.Program}:
  match r:
    case None{}:
      {==}
    case Some{+q}:
      out.ok(B.plain(q), p, q, {==}, h)

def out.if(pl: Bool, +p: B.Program, h: {B.plain(B.lower.if(pl, p)) == False{} : Bool}) -> {B.lower.if(pl, p) == p : B.Program}:
  match pl:
    case True{}:
      {==}
    case False{}:
      out.to(p, B.read(L.text(B.show(p), B.lib())), h)

def out(+p: B.Program, h: {B.plain(B.lower(p)) == False{} : Bool}) -> {B.lower(p) == p : B.Program}:
  out.if(B.plain(p), p, h)

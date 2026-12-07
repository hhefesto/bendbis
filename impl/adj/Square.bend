import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../proof/Notation.bend as N
import ./Cat.bend as C

# Level 2, the squares: each functor is a homomorphism of meanings. What
# F(p) means in Bendbis is what p means in Bend, and what G(q) means in
# Bend is what q means in Bendbis: the same book. So the two say the same
# of whatever is read off the book: the checker's verdict, and the answer
# of a def on one core, on every core and on the GPU.

# F's square
def sq.F(u: C.Up) -> {C.M.b(C.F(u)) == C.M.u(u) : Maybe<&2, S.Book>}:
  match u:
    case C.Up{p, pl}:
      {==}

# G's square
def sq.G(b: C.Bb) -> {C.M.u(C.G(b)) == C.M.b(b) : Maybe<&2, S.Book>}:
  match b:
    case C.Bb{q, lo}:
      N.lower_same(q)

# the squares, at the verdict
def sq.F.verdict(u: C.Up) -> {C.verdict(C.M.b(C.F(u))) == C.verdict(C.M.u(u)) : Maybe<&2, Bool>}:
  Equal.cong(Maybe<&2, S.Book>, Maybe<&2, Bool>, x => C.verdict(x), C.M.b(C.F(u)), C.M.u(u), sq.F(u))

def sq.G.verdict(b: C.Bb) -> {C.verdict(C.M.u(C.G(b))) == C.verdict(C.M.b(b)) : Maybe<&2, Bool>}:
  Equal.cong(Maybe<&2, S.Book>, Maybe<&2, Bool>, x => C.verdict(x), C.M.u(C.G(b)), C.M.b(b), sq.G(b))

# the squares, at the answer of every def, in every lane, at every fuel
def sq.F.answer(u: C.Up, l: Nat, n: Nat, k: Nat) -> {C.answer(l, n, k, C.M.b(C.F(u))) == C.answer(l, n, k, C.M.u(u)) : Maybe<&2, S.Tm>}:
  Equal.cong(Maybe<&2, S.Book>, Maybe<&2, S.Tm>, x => C.answer(l, n, k, x), C.M.b(C.F(u)), C.M.u(u), sq.F(u))

def sq.G.answer(b: C.Bb, l: Nat, n: Nat, k: Nat) -> {C.answer(l, n, k, C.M.u(C.G(b))) == C.answer(l, n, k, C.M.b(b)) : Maybe<&2, S.Tm>}:
  Equal.cong(Maybe<&2, S.Book>, Maybe<&2, S.Tm>, x => C.answer(l, n, k, x), C.M.u(C.G(b)), C.M.b(b), sq.G(b))

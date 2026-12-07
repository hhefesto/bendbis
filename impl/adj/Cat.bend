import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../proof/Notation.bend as N

# Bend and bendbis as two categories, and the two functors between them.
#
# Bend: upstream's programs, the ones with no addition (B.plain).
# Bendbis: bendbis's programs, the ones whose lowering has no addition
# (a program outside it is one lowering leaves as it is: Back.bend's
# `out`). A program means its book of the calculus (B.core), None where
# it names what it does not define. Programs are ordered by "means what":
# p below q when q is the book p is, wherever p is one. So each category
# is a preorder: there is at most one arrow from p to q, the identity is
# le.refl and composition le.trans.
#
# F : Bend -> Bendbis is the inclusion: an upstream program is a bendbis
# program, unchanged. G : Bendbis -> Bend is the lowering, B.lower.
#
# What this models is impl/Bend.bend's read, lower and core, the functions
# the laws name. That the command built from them and upstream's command
# say the same of a file is measured, not proved: impl/test/adj.sh.

# Bend's objects
type Up is Data:
  Up{+p: B.Program, +pl: {B.plain(p) == True{} : Bool}}

# Bendbis's objects
type Bb is Data:
  Bb{+q: B.Program, +lo: {B.plain(B.lower(q)) == True{} : Bool}}

def Up.prog(u: Up) -> B.Program:
  match u:
    case Up{p, pl}:
      p

def Bb.prog(b: Bb) -> B.Program:
  match b:
    case Bb{q, lo}:
      q

# a plain program's lowering is plain: it is the program
def F.lo(+p: B.Program, +pl: {B.plain(p) == True{} : Bool}) -> {B.plain(B.lower(p)) == True{} : Bool}:
  %Equal.sym(B.Program, B.lower(p), p, N.lower_plain(p, pl)) : {B.plain(_) == True{} : Bool}
  pl

# F, the inclusion
def F(u: Up) -> Bb:
  match u:
    case Up{+p, +pl}:
      Bb{p, F.lo(p, pl)}

# G, the lowering
def G(b: Bb) -> Up:
  match b:
    case Bb{q, lo}:
      Up{B.lower(q), lo}

# What a program means: its book
def M.u(u: Up) -> Maybe<&2, S.Book>:
  B.core(Up.prog(u))

def M.b(b: Bb) -> Maybe<&2, S.Book>:
  B.core(Bb.prog(b))

# a is below b: b is the book a is, wherever a is one
def Le(a: Maybe<&2, S.Book>, b: Maybe<&2, S.Book>) -> Type:
  @-bk: S.Book -> {a == Some{bk} : Maybe<&2, S.Book>} -> {b == Some{bk} : Maybe<&2, S.Book>}

# the arrows of Bend, and of Bendbis
def Le.u(u: Up, v: Up) -> Type:
  Le(M.u(u), M.u(v))

def Le.b(b: Bb, c: Bb) -> Type:
  Le(M.b(b), M.b(c))

# the identity, and composition
def le.refl(-a: Maybe<&2, S.Book>) -> Le(a, a):
  bk => e => e

def le.trans(-a: Maybe<&2, S.Book>, -b: Maybe<&2, S.Book>, -c: Maybe<&2, S.Book>, f: Le(a, b), g: Le(b, c)) -> Le(a, c):
  bk => e => g(bk, f(bk, e))

# equal meanings are below each other
def le.eq(-a: Maybe<&2, S.Book>, -b: Maybe<&2, S.Book>, e: {a == b : Maybe<&2, S.Book>}) -> Le(a, b):
  %e : Le(a, _)
  le.refl(a)

# The checker's verdict of a meaning: None where there is no book.
def verdict(m: Maybe<&2, S.Book>) -> Maybe<&2, Bool>:
  match m:
    case None{}:
      None{}
    case Some{bk}:
      Some{B.check(bk)}

# The answer of def k within n steps, in lane l: 0n one core, 1n every
# core, else the GPU.
def lane(l: Nat, n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>:
  match l:
    case 0n:
      B.one(n, bk, k)
    case 1n+0n:
      B.many(n, bk, k)
    case 1n+1n+r:
      B.gpu(n, bk, k)

def answer(l: Nat, n: Nat, k: Nat, m: Maybe<&2, S.Book>) -> Maybe<&2, S.Tm>:
  match m:
    case None{}:
      None{}
    case Some{bk}:
      lane(l, n, bk, k)

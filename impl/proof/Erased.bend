import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Check.bend as C
import ../Kernel.bend as Kn
import ./Logic.bend as G
import ./Closed.bend as Cl
import ./Fuel.bend as F

# LAW (erased), as LAWS.bend states it, is false: no proof of it exists.
# Here is a book the checker accepts where a def answers in 2 steps and
# its erasure does not (steps), and one where the two never answer the
# same, however many steps they get (no).
#
# Why. A def's leading lambdas and matches are its case tree, and the
# tree goes on through a function met with a variable (Spec.bend: walk,
# its case `Ap{q, f, Var{v}}`): in `x => (-y => z => z)(-x)` the tree is
# three lambdas deep. Erasure forgets a dead argument, variable or not
# (Spec.bend: erase): the body becomes `(-y => z => z)(-())`, the tree
# stops at the first lambda, and the rest is a leaf that takes two steps
# more. On one argument the first is a call that waits for its second, a
# value; the other is not a value and runs on to `z => z`.

def E5() -> S.Tm:
  S.Enu{[5n]}

# k : (x: <5>) -> (z: <5>) -> <5> = x => (-y => z => z)(-x)
def k.ty() -> S.Tm:
  S.All{S.Q1{}, E5(), S.All{S.Q1{}, E5(), E5()}}

def k.tm() -> S.Tm:
  S.Lam{S.Q1{}, S.Ap{S.Q0{}, S.Lam{S.Q0{}, S.Lam{S.Q1{}, S.Var{0n}}}, S.Var{0n}}}

# main : <5> = k(.5, .5)
def steps.bk() -> S.Book:
  [S.Def{k.ty(), k.tm()}, S.Def{E5(), S.Ap{S.Q1{}, S.Ap{S.Q1{}, S.Ref{0n}, S.Lab{5n}}, S.Lab{5n}}}]

# main : (z: <5>) -> <5> = k(.5)
def no.bk() -> S.Book:
  [S.Def{k.ty(), k.tm()}, S.Def{S.All{S.Q1{}, E5(), E5()}, S.Ap{S.Q1{}, S.Ref{0n}, S.Lab{5n}}}]

# The checker asks three things of a book (Bend.bend: check). Two of them
# are computed here, on both books: their live parts are affine, and the
# kernel accepts them (so they are well typed: Sound.bend). The third,
# that the rules accept them as they stand, is a hypothesis below:
# upstream's kernel runs out of fuel on the rules (their depth bounds are
# numbers of millions), so `bend --verdict` cannot compute it. It is
# computed apart, by upstream's checker and by the rules compiled
# (impl/test/erased.sh).
def steps.aff() -> {B.aff(steps.bk()) == True{} : Bool}:
  {==}

def steps.kn() -> {Kn.book(steps.bk()) == True{} : Bool}:
  {==}

def no.aff() -> {B.aff(no.bk()) == True{} : Bool}:
  {==}

def no.kn() -> {Kn.book(no.bk()) == True{} : Bool}:
  {==}

def ok.of(+bk: S.Book, aff: {B.aff(bk) == True{} : Bool}, rules: {C.typed(bk) == True{} : Bool}, kn: {Kn.book(bk) == True{} : Bool}) -> {B.check(bk) == True{} : Bool}:
  Cl.and.i(B.aff(bk), Bool.and(C.typed(bk), Kn.book(bk)), aff, Cl.and.i(C.typed(bk), Kn.book(bk), rules, kn))

def IsTm(m: Maybe<&2, S.Tm>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{d}:
      Unit

# In 2 steps `main` answers .5, and in the erased book it has no answer
# yet (it has one in 4).
def steps.differ(e: {S.erase.out(S.eval(False{}, 2n, steps.bk(), S.Ref{1n})) == S.erase.out(S.eval(False{}, 2n, S.erase.book(steps.bk()), S.Ref{1n})) : Maybe<&2, S.Tm>}) -> Empty:
  %e : IsTm(_)
  Unit{}

def Erased() -> Type:
  @bk: S.Book -> @ok: {B.check(bk) == True{} : Bool} -> @n: Nat -> @k: Nat -> {S.erase.out(S.eval(False{}, n, bk, S.Ref{k})) == S.erase.out(S.eval(False{}, n, S.erase.book(bk), S.Ref{k})) : Maybe<&2, S.Tm>}

# The law has no proof, the rules accepting the book.
def steps(rules: {C.typed(steps.bk()) == True{} : Bool}, pf: Erased()) -> Empty:
  steps.differ(pf(steps.bk(), ok.of(steps.bk(), steps.aff(), rules, steps.kn()), 2n, 1n))

# And not for want of steps. `main`, in 1 step and from then on, is the
# call k(.5), a value; in the erased book, in 3 steps and from then on, it
# is the function z => z.
def no.a() -> S.Tm:
  S.Ap{S.Q1{}, S.Ref{0n}, S.Lab{5n}}

def no.b() -> S.Tm:
  S.Lam{S.Q1{}, S.Var{0n}}

def is.lam(m: Maybe<&2, S.Tm>) -> Bool:
  match m:
    case Some{S.Lam{q, f}}:
      True{}
    case u:
      False{}

def no.differ(+m: Nat, e: {S.erase.out(S.eval(False{}, Nat.add(m, 3n), no.bk(), S.Ref{1n})) == S.erase.out(S.eval(False{}, Nat.add(m, 3n), S.erase.book(no.bk()), S.Ref{1n})) : Maybe<&2, S.Tm>}) -> Empty:
  %Equal.trans(Maybe<&2, S.Tm>, Some{no.a()}, S.erase.out(S.eval(False{}, Nat.add(m, 3n), no.bk(), S.Ref{1n})), Some{no.b()},
    Equal.sym(Maybe<&2, S.Tm>, S.erase.out(S.eval(False{}, Nat.add(m, 3n), no.bk(), S.Ref{1n})), Some{no.a()},
      Equal.cong(Maybe<&2, S.Tm>, Maybe<&2, S.Tm>, S.erase.out, S.eval(False{}, Nat.add(m, 3n), no.bk(), S.Ref{1n}), Some{no.a()}, F.fuel(False{}, 3n, m, no.bk(), S.Ref{1n}, no.a(), {==}))),
    Equal.trans(Maybe<&2, S.Tm>, S.erase.out(S.eval(False{}, Nat.add(m, 3n), no.bk(), S.Ref{1n})), S.erase.out(S.eval(False{}, Nat.add(m, 3n), S.erase.book(no.bk()), S.Ref{1n})), Some{no.b()}, e,
      Equal.cong(Maybe<&2, S.Tm>, Maybe<&2, S.Tm>, S.erase.out, S.eval(False{}, Nat.add(m, 3n), S.erase.book(no.bk()), S.Ref{1n}), Some{no.b()}, F.fuel(False{}, 3n, m, S.erase.book(no.bk()), S.Ref{1n}, no.b(), {==})))) : G.So(Bool.not(is.lam(_)))
  Unit{}

def no(rules: {C.typed(no.bk()) == True{} : Bool}, +m: Nat, pf: Erased()) -> Empty:
  no.differ(m, pf(no.bk(), ok.of(no.bk(), no.aff(), rules, no.kn()), Nat.add(m, 3n), 1n))

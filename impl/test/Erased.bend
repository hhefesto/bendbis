import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Check.bend as C
import ../Kernel.bend as Kn

# The law erased, seen on two books. They are the books where the law
# failed while erasure forgot every dead argument (its second book
# answered otherwise from 3 steps on): since a dead argument that is a
# variable stays (Spec.bend: erase.dead), a def's case tree is as deep in
# the erased book as in the book, and they answer the same.
#
#   k = x => (-y => z => z)(-x)
#
# The tree goes on through a function met with a variable (Spec.bend:
# walk), so k's is three lambdas deep, and `(-y => z => z)(-x)` keeps its
# `-x` when erased. Run, this prints what the three parts of the checker
# say of each book, compiled, and what a def and its erasure answer step
# by step (test/erased.sh). The law itself is proved of every book the
# checker accepts (impl/proof/Erased.bend, impl/proof/Checked.bend).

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

# The rules accept the two books as they stand: upstream's checker
# computes it (`bend Erased.bend --check-only`); its kernel runs out of
# fuel on the rules.
def steps.rules() -> {C.typed(steps.bk()) == True{} : Bool}:
  {==}

def no.rules() -> {C.typed(no.bk()) == True{} : Bool}:
  {==}

def tm(t: S.Tm) -> String:
  match t:
    case S.Lab{k}:
      "." ++ Nat.show(k)
    case S.Ap{q, S.Ref{k}, S.Lab{j}}:
      "def " ++ Nat.show(k) ++ " on ." ++ Nat.show(j) ++ ", waiting"
    case S.Lam{q, S.Var{i}}:
      "the function z => z"
    case u:
      "another term"

def ans(o: Maybe<&2, S.Tm>) -> String:
  match o:
    case None{}:
      "no answer yet"
    case Some{t}:
      tm(t)

def yn(b: Bool) -> String:
  match b:
    case True{}:
      "yes"
    case False{}:
      "no"

def says(+bk: S.Book) -> String:
  "the checker accepts it: " ++ yn(B.check(bk)) ++ " (affine " ++ yn(B.aff(bk)) ++ ", the rules " ++ yn(C.typed(bk)) ++ ", the kernel " ++ yn(Kn.book(bk)) ++ ")"

def line(+bk: S.Book, +n: Nat) -> String:
  "  within " ++ Nat.show(n) ++ " steps: " ++ ans(S.erase.out(S.eval(False{}, n, bk, S.Ref{1n}))) ++ " | erased: " ++ ans(S.erase.out(S.eval(False{}, n, S.erase.book(bk), S.Ref{1n})))

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("main = k(.5, .5), with k = x => (-y => z => z)(-x): " ++ says(steps.bk()))
    IO.print(line(steps.bk(), 0n))
    IO.print(line(steps.bk(), 1n))
    IO.print(line(steps.bk(), 2n))
    IO.print(line(steps.bk(), 3n))
    IO.print(line(steps.bk(), 4n))
    IO.print(line(steps.bk(), 5n))
    IO.print("main = k(.5): " ++ says(no.bk()))
    IO.print(line(no.bk(), 0n))
    IO.print(line(no.bk(), 1n))
    IO.print(line(no.bk(), 2n))
    IO.print(line(no.bk(), 3n))
    IO.print(line(no.bk(), 4n))
    IO.print(line(no.bk(), 40n))

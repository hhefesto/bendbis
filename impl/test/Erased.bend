import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Check.bend as C
import ../Kernel.bend as Kn
import ../proof/Erased.bend as Er

# The hypothesis of impl/proof/Erased.bend, computed: the rules accept the
# two books as they stand. Upstream's checker computes it (`bend
# Erased.bend --check-only`); its kernel runs out of fuel on the rules.
# Run, it prints what the three parts of the checker say of each book,
# compiled, and what a def and its erasure answer step by step
# (test/erased.sh).
def steps.rules() -> {C.typed(Er.steps.bk()) == True{} : Bool}:
  {==}

def no.rules() -> {C.typed(Er.no.bk()) == True{} : Bool}:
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
    IO.print("main = k(.5, .5), with k = x => (-y => z => z)(-x): " ++ says(Er.steps.bk()))
    IO.print(line(Er.steps.bk(), 0n))
    IO.print(line(Er.steps.bk(), 1n))
    IO.print(line(Er.steps.bk(), 2n))
    IO.print(line(Er.steps.bk(), 3n))
    IO.print(line(Er.steps.bk(), 4n))
    IO.print(line(Er.steps.bk(), 5n))
    IO.print("main = k(.5): " ++ says(Er.no.bk()))
    IO.print(line(Er.no.bk(), 0n))
    IO.print(line(Er.no.bk(), 1n))
    IO.print(line(Er.no.bk(), 2n))
    IO.print(line(Er.no.bk(), 3n))
    IO.print(line(Er.no.bk(), 4n))
    IO.print(line(Er.no.bk(), 40n))

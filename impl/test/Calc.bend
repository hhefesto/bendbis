import Base
import ../../Spec.bend as S
import ../Parse.bend as P
import ../Elab.bend as E
import ../Check.bend as C
import ../Show.bend as W
import ../Map.bend as M

# The calculus's own run of a def of a program: Calc BASE FILE NAME STEPS
# prints what Spec.bend's eval answers for the def NAME of FILE's book
# (FILE imports Base alone) within STEPS steps, on one lane and on every
# lane; with a fifth word, also the steps it took on each (S.took),
# which doubles the time. This is the machine the
# laws `one`, `many` and `gpu` are stated against; test/calc.sh compares
# the compiled lanes with it.

def cat.fin(r: File & Result<&1, &1, U32 & String, String>) -> IO(String):
  (f2, res) = r
  do IO<String>:
    File.close(f2)
    IO.pass(String, res)

def cat(path: String) -> IO(String):
  do IO<String>:
    f : File <- IO.try(File, File.open(path, "r"))
    r : File & Result<&1, &1, U32 & String, String> <- File.read(f, 100000000)
    cat.fin(r)

def k.of(g: E.Glo, n: String) -> Nat:
  match g:
    case E.Glo{names, types, laws, bl}:
      E.k.of(M.get(E.GE, names, n))

def show(g: E.Glo, r: Maybe<&2, S.Tm>) -> String:
  match r:
    case None{}:
      "None"
    case Some{t}:
      W.show(g, t)

def go(+fx: S.Book, +g: E.Glo, +k: Nat, +n: Nat) -> IO(Unit):
  do IO<Unit>:
    IO.print("one lane: " ++ show(g, S.eval(False{}, n, fx, S.Ref{k})))
    IO.print("every lane: " ++ show(g, S.eval(True{}, n, fx, S.Ref{k})))

def go.steps(+fx: S.Book, +g: E.Glo, +k: Nat, +n: Nat) -> IO(Unit):
  do IO<Unit>:
    IO.print("one lane: " ++ show(g, S.eval(False{}, n, fx, S.Ref{k})) ++ " in " ++ Nat.show(S.took(False{}, n, fx, S.Ref{k})) ++ " steps")
    IO.print("every lane: " ++ show(g, S.eval(True{}, n, fx, S.Ref{k})) ++ " in " ++ Nat.show(S.took(True{}, n, fx, S.Ref{k})) ++ " rounds")

def go.pick(steps: Bool, fx: S.Book, g: E.Glo, k: Nat, n: Nat) -> IO(Unit):
  match steps:
    case True{}:
      go.steps(fx, g, k, n)
    case False{}:
      go(fx, g, k, n)

def run2(o: E.Out, n: Nat, name: String, steps: Bool) -> IO(Unit):
  match o:
    case E.Out{+bk, dn, +g, todo, tr}:
      go.pick(steps, C.fixed(C.book(bk), bk), g, k.of(g, name), n)

def run(base: String, src: String, n: Nat, name: String, steps: Bool) -> IO(Unit):
  run2(E.elab([E.Mod{E.FX{"", Nil{}, True{}}, P.parse(base)}, E.Mod{E.FX{"", Nil{}, False{}}, P.parse(src)}]), n, name, steps)

def main2(args: List<String>) -> IO(Unit):
  match args:
    case Con{a0, Con{bp, Con{p, Con{name, Con{steps, r}}}}}:
      do IO<Unit>:
        b : String <- cat(bp)
        s : String <- cat(p)
        run(b, s, Maybe.default(&2, Nat, Nat.read(steps), 0n), name, Bool.not(List.is_empty(&1, String, r)))
    case o:
      IO.print("usage: Calc BASE FILE NAME STEPS [steps]")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    main2(args)

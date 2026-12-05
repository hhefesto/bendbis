import Base
import ../Spec.bend as S

type Program is Data:
  Program{+text: String}

def read(s: String) -> Maybe<&2, Program>:
  Some{Program{s}}

def show(p: Program) -> String:
  match p:
    case Program{t}:
      t

def lower(p: Program) -> Program:
  p

def plain(p: Program) -> Bool:
  True{}

def core(p: Program) -> Maybe<&2, S.Book>:
  None{}

def check(bk: S.Book) -> Bool:
  False{}

def one(n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>:
  S.eval(False{}, n, bk, S.Ref{k})

def many(n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>:
  S.eval(True{}, n, bk, S.Ref{k})

def gpu(n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>:
  S.eval(True{}, n, bk, S.Ref{k})

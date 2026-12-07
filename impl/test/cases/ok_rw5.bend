import Base

def f(-u: Nat, -a: Nat, h: {a == u : Nat} & (@x:Nat -> {a == a : Nat})) -> {a == u : Nat} & (@x:Nat -> {a == a : Nat}):
  h

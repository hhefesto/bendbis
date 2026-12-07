import Base

def f(-u: Nat, -a: Nat, e: {a == u : Nat}, h: @x:Nat -> {a == a : Nat}) -> @x:Nat -> {a == u : Nat}:
  %e : (@x:Nat -> {a == _ : Nat})
  h

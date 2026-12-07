import Base

def f(-u: Nat, -a: Nat, e: {a == u : Nat}) -> &x:Nat -> {a == u : Nat}:
  %e : (&x:Nat -> {a == _ : Nat})
  (0n, {==})

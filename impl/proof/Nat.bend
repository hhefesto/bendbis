import Base
import ./Logic.bend as G

# Nat: the few facts the proofs on variables need.

def cong.suc(-a: Nat, -b: Nat, e: {a == b : Nat}) -> {1n+a == 1n+b : Nat}:
  %e : {1n+a == 1n+_ : Nat}
  {==}

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def inj.suc(-a: Nat, -b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  %e : {a == pred(_) : Nat}
  {==}

# nothing is under 0
def lt0(i: Nat) -> {Nat.is_lt(i, 0n) == False{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      {==}

def add1(i: Nat) -> {Nat.add(i, 1n) == 1n+i : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      cong.suc(Nat.add(p, 1n), 1n+p, add1(p))

def add0(i: Nat) -> {Nat.add(i, 0n) == i : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      cong.suc(Nat.add(p, 0n), p, add0(p))

def add.suc(i: Nat, -k: Nat) -> {Nat.add(i, 1n+k) == 1n+Nat.add(i, k) : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      cong.suc(Nat.add(p, 1n+k), 1n+Nat.add(p, k), add.suc(p, k))

def is.zero(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Empty

# 1n+i is not i
def suc.ne(i: Nat, e: {1n+i == i : Nat}) -> Empty:
  match i:
    case 0n:
      %Equal.sym(Nat, 1n, 0n, e) : is.zero(_)
      Unit{}
    case 1n+p:
      suc.ne(p, inj.suc(1n+p, p, e))

# the same, read the other way: a rewrite puts the left side where the
# right one is, so these take a sum to its plain form
def add1r(i: Nat) -> {1n+i == Nat.add(i, 1n) : Nat}:
  Equal.sym(Nat, Nat.add(i, 1n), 1n+i, add1(i))

def add0r(i: Nat) -> {i == Nat.add(i, 0n) : Nat}:
  Equal.sym(Nat, Nat.add(i, 0n), i, add0(i))

def add.sucr(i: Nat, -k: Nat) -> {1n+Nat.add(i, k) == Nat.add(i, 1n+k) : Nat}:
  Equal.sym(Nat, Nat.add(i, 1n+k), 1n+Nat.add(i, k), add.suc(i, k))

def add.assoc(a: Nat, -b: Nat, -c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      cong.suc(Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), add.assoc(p, b, c))

# is_eq says what it should
def eq.reflr(k: Nat) -> {True{} == Nat.is_eq(k, k) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      eq.reflr(p)

def eq.yes(j: Nat, k: Nat, e: {Nat.is_eq(j, k) == True{} : Bool}) -> {j == k : Nat}:
  match j k:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, (%e : G.So(Bool.not(_)); Unit{}))
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, (%e : G.So(Bool.not(_)); Unit{}))
    case 1n+p 1n+q:
      cong.suc(p, q, eq.yes(p, q, e))

import Base

# Small lemmas the proofs share.

# a Bool as a claim: True holds, False does not
def So(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def and.l(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def and.r(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      Empty.absurd({b == True{} : Bool}, (%e : So(Bool.not(_)); Unit{}))

# Two proofs of one equality between Bools are one proof: each is
# canon of its ends, which does not look at it.
def canon(x: Bool, y: Bool, e: {x == y : Bool}) -> {x == y : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Empty.absurd({True{} == False{} : Bool}, (%e : So(Bool.not(Bool.xor(True{}, _))); Unit{}))
    case False{} True{}:
      Empty.absurd({False{} == True{} : Bool}, (%e : So(Bool.xor(False{}, Bool.not(_))); Unit{}))

def canon.refl(x: Bool) -> {{==} == canon(x, x, {==}) : {x == x : Bool}}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def canon.eq(x: Bool, y: Bool, e: {x == y : Bool}) -> {e == canon(x, y, e) : {x == y : Bool}}:
  %E@e : {E == canon(x, _, E) : {x == _ : Bool}}
  canon.refl(x)

def canon.true(x: Bool, e1: {x == True{} : Bool}, e2: {x == True{} : Bool}) -> {canon(x, True{}, e1) == canon(x, True{}, e2) : {x == True{} : Bool}}:
  match x:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({canon(False{}, True{}, e1) == canon(False{}, True{}, e2) : {False{} == True{} : Bool}}, (%e1 : So(Bool.xor(False{}, Bool.not(_))); Unit{}))

def uip(+x: Bool, +e1: {x == True{} : Bool}, +e2: {x == True{} : Bool}) -> {e1 == e2 : {x == True{} : Bool}}:
  Equal.trans({x == True{} : Bool}, e1, canon(x, True{}, e1), e2, canon.eq(x, True{}, e1),
    Equal.trans({x == True{} : Bool}, canon(x, True{}, e1), canon(x, True{}, e2), e2, canon.true(x, e1, e2),
      Equal.sym({x == True{} : Bool}, e2, canon(x, True{}, e2), canon.eq(x, True{}, e2))))

# Nat
# ---

def add.zero(m: Nat) -> {Nat.add(m, 0n) == m : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      %add.zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def add.succ(m: Nat, -k: Nat) -> {Nat.add(m, 1n+k) == 1n+Nat.add(m, k) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      %add.succ(p, k) : {1n+Nat.add(p, 1n+k) == 1n+_ : Nat}
      {==}

def le.zero(x: Nat) -> {Nat.is_le(0n, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      {==}

def le.add(s: Nat, x: Nat) -> {Nat.is_le(s, Nat.add(s, x)) == True{} : Bool}:
  match s:
    case 0n:
      le.zero(x)
    case 1n+p:
      le.add(p, x)

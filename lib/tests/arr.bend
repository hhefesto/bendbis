import Base
import ../Arr.bend as A

# lib/tests/arr.bend: lib/Arr.bend's whole law, tested on a compiled build
# (DESIGN.md, "ana-fit", the array type). For each configuration (depth d,
# leaf depth l) an Arr of 2^d zeros takes N writes (half by Nat index,
# up to 2^40, half by U32 index), then N reads at the written indices and N
# at new ones, by both forms, and N reads of the clone's second copy;
# each read is held against the model, a log of the writes: a read at j
# answers the newest write whose index is j mod 2^d, else 0 (the list
# meaning: cell j mod n). Where the Arr is one leaf (d <= l), the same
# writes go to a Base Array too, and each U32 read must give its bits.
# The configurations run at once, over a balanced tree of parallel lets;
# one line each, every line must say 0 differ.
#   bend lib/tests/arr.bend -o arr && ./arr +RTS --threads 8 -RTS

type W is Data:
  W{i: Nat, v: F32}

def xs(+x: U32) -> U32:
  +a = (x .^. (x << 13n : U32) : U32)
  +b = (a .^. (a >> 17n : U32) : U32)
  (b .^. (b << 5n : U32) : U32)

# the k-th index of a run from seed s: a U32, or (odd k) a Nat past 2^32
def idx(+s: U32, +k: U32) -> Nat:
  +lo = U32.to_nat(s)
  +hi = U32.to_nat((xs(s) .&. 255 : U32))
  Bool.pick(Nat, U32.is_eq((k .&. 1 : U32), 1), Nat.add(Nat.mul(hi, Nat.mul(U32.to_nat(65536), U32.to_nat(65536))), lo), lo)

# the model's read: the newest write to j's cell, else 0
def look(log: List<&2, W>, z: Bool, v: F32, +n: Nat, +j: Nat) -> F32:
  match log z:
    case _ True{}:
      v
    case Nil{} False{}:
      0.0
    case Con{W{+i, w}, t} False{}:
      look(t, Nat.is_eq(Nat.mod(i, n), Nat.mod(j, n)), w, n, j)

# a write: by Nat index (odd k), else by U32 (its low 32 bits)
def put(z: Bool, x: A.Arr<F32>, +i: Nat, v: F32) -> A.Arr<F32>:
  match z:
    case True{}:
      A.set.n(~F32, x, i, v)
    case False{}:
      A.set(~F32, x, U32.from_nat(i), v)

def sets(c: Nat, x: A.Arr<F32>, +s: U32, log: List<&2, W>, +k: U32) -> A.Arr<F32> & List<&2, W>:
  match c:
    case 0n:
      (x, log)
    case 1n+p:
      +v = F32.from_nat(U32.to_nat((k + 1 : U32)))
      +i = idx(s, k)
      sets(p, put(U32.is_eq((k .&. 1 : U32), 1), x, i, v), xs(s), W{i, v} <> log, (k + 1 : U32))

def read(z: Bool, x: A.Arr<F32>, +i: Nat) -> A.Arr<F32> & F32:
  match z:
    case True{}:
      A.get.n(~F32, x, i)
    case False{}:
      A.get(~F32, x, U32.from_nat(i))

def gets.one(r: A.Arr<F32> & F32, +m: F32, +b: U32) -> A.Arr<F32> & U32:
  (x, y) = r
  (x, (b + Bool.to_u32(Bool.not(U32.is_eq(F32.bits(y), F32.bits(m)))) : U32))

# c reads from seed s on, each counted when it differs from the model
def gets(c: Nat, r: A.Arr<F32> & U32, +s: U32, +k: U32, +log: List<&2, W>, +n: Nat) -> A.Arr<F32> & U32:
  match c:
    case 0n:
      r
    case 1n+p:
      (x, b) = r
      +i = idx(s, k)
      gets(p, gets.one(read(U32.is_eq((k .&. 1 : U32), 0), x, i), look(log, False{}, 0.0, n, i), b), xs(s), (k + 1 : U32), log, n)

def snd(r: A.Arr<F32> & U32) -> U32:
  (x, b) = r
  b

# both copies of a clone (Arr.clone) answer the model
def chk.two(+c: Nat, p: A.Arr<F32> & A.Arr<F32>, +s: U32, +n: Nat, +log: List<&2, W>) -> U32:
  (x, y) = p
  +a = snd(gets(c, gets(c, (x, 0), s, 0, log, n), (s + 2654435769 : U32), 0, log, n))
  +b = snd(gets(c, (y, 0), (s + 1013904223 : U32), 0, log, n))
  (a + b : U32)

def chk.reads(+c: Nat, r: A.Arr<F32> & List<&2, W>, +s: U32, +n: Nat) -> U32:
  (x, +log) = r
  chk.two(c, A.clone(~F32, x), s, n, log)

# Base's Array beside a one-leaf Arr: the same U32 writes, then each read's
# bits compared
def bsets(c: Nat, a: Array<F32>, x: A.Arr<F32>, +s: U32, +k: U32) -> Array<F32> & A.Arr<F32>:
  match c:
    case 0n:
      (a, x)
    case 1n+p:
      +v = F32.from_nat(U32.to_nat((k + 1 : U32)))
      +u = U32.from_nat(idx(s, k))
      bsets(p, Array.set(F32, a, u, v), A.set(~F32, x, u, v), xs(s), (k + 1 : U32))

def bget.cmp(ra: Array<F32> & F32, rx: A.Arr<F32> & F32, +b: U32) -> Array<F32> & A.Arr<F32> & U32:
  (a, y) = ra
  (x, w) = rx
  (a, x, (b + Bool.to_u32(Bool.not(U32.is_eq(F32.bits(y), F32.bits(w)))) : U32))

def bgets(c: Nat, r: Array<F32> & A.Arr<F32> & U32, +s: U32) -> Array<F32> & A.Arr<F32> & U32:
  match c:
    case 0n:
      r
    case 1n+p:
      (a, x, b) = r
      +u = (xs(s) .^. s : U32)
      bgets(p, bget.cmp(Array.get(F32, a, u), A.get(~F32, x, u), b), xs(s))

def btrd(r: Array<F32> & A.Arr<F32> & U32) -> U32:
  (a, x, b) = r
  b

def base.go(+c: Nat, r: Array<F32> & A.Arr<F32>, +s: U32) -> U32:
  (a, x) = r
  btrd(bgets(Nat.add(c, c), (a, x, 0), s))

def base.twin(z: Bool, +d: Nat, +l: Nat, +c: Nat, +s: U32) -> String:
  match z:
    case True{}:
      ", Base's Array " ++ U32.show(base.go(c, bsets(c, Array.new(F32, d, 0.0), A.new(~F32, d, l, 0.0), s, 0), (s + 1 : U32))) ++ " differ"
    case False{}:
      ""

def chk(+d: Nat, +l: Nat, +c: Nat) -> String:
  +s = (U32.from_nat(d) * 2246822519 + U32.from_nat(l) * 3266489917 + 374761393 : U32)
  +n = A.pow2(d)
  +bad = chk.reads(c, sets(c, A.new(~F32, d, l, 0.0), s, Nil{}, 0), s, n)
  "depth " ++ Nat.show(d) ++ " leaf " ++ Nat.show(Nat.min(d, l)) ++ ": " ++ Nat.show(Nat.mul(3n, c)) ++ " reads, " ++ U32.show(bad) ++ " differ" ++ base.twin(Nat.is_le(d, l), d, l, c, s) ++ "\n"

type Ct is Data:
  CtNil{}
  CtOne{d: Nat, l: Nat}
  CtTwo{a: Ct, b: Ct}

def ct.run(t: Ct, +c: Nat) -> String:
  match t:
    case CtNil{}:
      ""
    case CtOne{d, l}:
      chk(d, l, c)
    case CtTwo{a, b}:
      x y = ct.run(a, c) ct.run(b, c)
      x ++ y

def configs() -> Ct:
  CtTwo{CtTwo{CtTwo{CtTwo{CtOne{0n, 31n}, CtOne{1n, 0n}}, CtTwo{CtOne{3n, 1n}, CtOne{5n, 2n}}},
               CtTwo{CtTwo{CtOne{8n, 3n}, CtOne{10n, 10n}}, CtTwo{CtOne{12n, 4n}, CtOne{14n, 7n}}}},
        CtTwo{CtTwo{CtTwo{CtOne{16n, 16n}, CtOne{17n, 0n}}, CtTwo{CtOne{20n, 6n}, CtOne{22n, 11n}}},
               CtTwo{CtTwo{CtOne{24n, 24n}, CtOne{24n, 20n}}, CtTwo{CtOne{26n, 13n}, CtOne{6n, 31n}}}}}

def main() -> IO(Unit):
  +out = ct.run(configs(), 1500n)
  do IO<Unit>:
    IO.print(out)

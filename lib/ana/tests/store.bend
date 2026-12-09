import Base

# lib/ana/tests/store.bend: STORE.bend's get and set laws past depth 2,
# tested on a compiled build. At each depth d an array of 2^d zeros takes
# N writes at pseudo-random U32 indices (every bit of the index random, so
# most wrap), then N reads at the same indices and N at new ones; each read
# is held against the model: a log of the writes, where a read at j answers
# the newest write whose index agrees with j on its d low bits, else 0.
# (That is the meaning `at(put(..))` gives by the laws at.put and at.new,
# with `bits` reading the d low bits.) The depths run at once, over a
# balanced tree of parallel lets; one line per depth; every line must say 0 differ.
#   bend lib/ana/tests/store.bend -o store && ./store +RTS --threads 8 -RTS

type W is Data:
  W{i: U32, v: F32}

def xs(+x: U32) -> U32:
  +a = (x .^. (x << 13n : U32) : U32)
  +b = (a .^. (a >> 17n : U32) : U32)
  (b .^. (b << 5n : U32) : U32)

# the model's read: the newest write to j's cell, else 0 (z: the entry
# before matched; Bool.pick would walk the whole log, so a match)
def look(log: List<&2, W>, z: Bool, v: F32, +mask: U32, +j: U32) -> F32:
  match log z:
    case _ True{}:
      v
    case Nil{} False{}:
      0.0
    case Con{W{+i, w}, t} False{}:
      look(t, U32.is_eq(U32.and(i, mask), U32.and(j, mask)), w, mask, j)

def sets(n: Nat, a: Array<F32>, +seed: U32, log: List<&2, W>, +k: U32) -> Array<F32> & List<&2, W>:
  match n:
    case 0n:
      (a, log)
    case 1n+p:
      +v = F32.from_nat(U32.to_nat((k + 1 : U32)))
      sets(p, Array.set(F32, a, seed, v), xs(seed), W{seed, v} <> log, (k + 1 : U32))

def gets.one(r: Array<F32> & F32, +m: F32, +b: U32) -> Array<F32> & U32:
  (a, x) = r
  (a, (b + Bool.to_u32(Bool.not(F32.is_eq(x, m))) : U32))

# n reads from seed on, each counted when it differs from the model
def gets(n: Nat, r: Array<F32> & U32, +seed: U32, +log: List<&2, W>, +mask: U32) -> Array<F32> & U32:
  match n:
    case 0n:
      r
    case 1n+p:
      (a, b) = r
      gets(p, gets.one(Array.get(F32, a, seed), look(log, False{}, 0.0, mask, seed), b), xs(seed), log, mask)

def chk.sum(r: Array<F32> & U32) -> U32:
  (a, b) = r
  b

# the reads at the written indices, then at new ones
def chk.reads(+n: Nat, r: Array<F32> & List<&2, W>, +seed: U32, +mask: U32) -> U32:
  (a, +log) = r
  chk.sum(gets(n, gets(n, (a, 0), seed, log, mask), (seed + 2654435769 : U32), log, mask))

def chk(+d: Nat, +n: Nat) -> String:
  +seed = (U32.from_nat(d) * 2246822519 + 3266489917 : U32)
  +mask = U32.sub(U32.shln(1, d), 1)
  +bad = chk.reads(n, sets(n, Array.new(F32, d, 0.0), seed, Nil{}, 0), seed, mask)
  "depth " ++ Nat.show(d) ++ ": " ++ Nat.show(Nat.add(n, n)) ++ " reads, " ++ U32.show(bad) ++ " differ\n"

type Dt is Data:
  DtNil{}
  DtOne{d: Nat}
  DtTwo{l: Dt, r: Dt}

def dt.run(t: Dt, +n: Nat) -> String:
  match t:
    case DtNil{}:
      ""
    case DtOne{d}:
      chk(d, n)
    case DtTwo{l, r}:
      a b = dt.run(l, n) dt.run(r, n)
      a ++ b

def depths() -> Dt:
  DtTwo{DtTwo{DtTwo{DtOne{0n}, DtOne{1n}}, DtTwo{DtOne{2n}, DtOne{3n}}},
    DtTwo{DtTwo{DtOne{5n}, DtTwo{DtOne{9n}, DtOne{14n}}}, DtTwo{DtOne{20n}, DtTwo{DtOne{24n}, DtOne{27n}}}}}

def main() -> IO(Unit):
  +out = dt.run(depths(), 3000n)
  do IO<Unit>:
    IO.print(out)

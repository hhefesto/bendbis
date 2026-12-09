import Base
import ../Arr.bend as A

# lib/tests/arrbench.bend MODE D: the cost of a store's reads and writes,
# Base's Array against bendbis's Arr, the way ana fills and reads its store
# (Dense/Io.bend's put and get: one cell after another by U32 offset).
# 2^D cells: each set to its index (as an F32), then each read and summed
# (F32.add, in order); prints the sum's bits, the same in every mode.
# MODE: base (Array), one (an Arr of one leaf), four (an Arr of four
# leaves), nat (one leaf, by Nat index).

def b.put(c: Nat, a: Array<F32>, +i: U32) -> Array<F32>:
  match c:
    case 0n:
      a
    case 1n+p:
      b.put(p, Array.set(F32, a, i, U32.to_f32(i)), U32.inc(i))

def x.put(c: Nat, a: A.Arr<F32>, +i: U32) -> A.Arr<F32>:
  match c:
    case 0n:
      a
    case 1n+p:
      x.put(p, A.set(~F32, a, i, U32.to_f32(i)), U32.inc(i))

def n.put(c: Nat, a: A.Arr<F32>, +i: Nat) -> A.Arr<F32>:
  match c:
    case 0n:
      a
    case 1n+p:
      n.put(p, A.set.n(~F32, a, i, F32.from_nat(i)), 1n+i)

# the reads: a state of the store and the sum so far, one cell a step
def b.fin(q: Array<F32> & F32, +s: F32) -> Array<F32> & F32:
  (a2, x) = q
  (a2, F32.add(s, x))

def b.add(r: Array<F32> & F32, +i: U32) -> Array<F32> & F32:
  (a, s) = r
  b.fin(Array.get(F32, a, i), s)

def b.sum(c: Nat, r: Array<F32> & F32, +i: U32) -> F32:
  match c:
    case 0n:
      Pair.snd(Array<F32>, F32, r)
    case 1n+p:
      b.sum(p, b.add(r, i), U32.inc(i))

def x.fin(q: A.Arr<F32> & F32, +s: F32) -> A.Arr<F32> & F32:
  (a2, x) = q
  (a2, F32.add(s, x))

def x.add(r: A.Arr<F32> & F32, +i: U32) -> A.Arr<F32> & F32:
  (a, s) = r
  x.fin(A.get(~F32, a, i), s)

def x.sum(c: Nat, r: A.Arr<F32> & F32, +i: U32) -> F32:
  match c:
    case 0n:
      Pair.snd(A.Arr<F32>, F32, r)
    case 1n+p:
      x.sum(p, x.add(r, i), U32.inc(i))

def n.fin(q: A.Arr<F32> & F32, +s: F32) -> A.Arr<F32> & F32:
  (a2, x) = q
  (a2, F32.add(s, x))

def n.add(r: A.Arr<F32> & F32, +i: Nat) -> A.Arr<F32> & F32:
  (a, s) = r
  n.fin(A.get.n(~F32, a, i), s)

def n.sum(c: Nat, r: A.Arr<F32> & F32, +i: Nat) -> F32:
  match c:
    case 0n:
      Pair.snd(A.Arr<F32>, F32, r)
    case 1n+p:
      n.sum(p, n.add(r, i), 1n+i)

# a mode's number (Bool.pick runs both arms, so only on these constants)
def code(+m: String) -> Nat:
  Bool.pick(Nat, String.eq(m, "base"), 0n, Bool.pick(Nat, String.eq(m, "one"), 1n, Bool.pick(Nat, String.eq(m, "four"), 2n, 3n)))

def run.k(k: Nat, +d: Nat, +c: Nat) -> F32:
  match k:
    case 0n:
      b.sum(c, (b.put(c, Array.new(F32, d, 0.0), 0), 0.0), 0)
    case 1n:
      x.sum(c, (x.put(c, A.new(~F32, d, 31n, 0.0), 0), 0.0), 0)
    case 2n:
      x.sum(c, (x.put(c, A.new(~F32, d, Nat.sub(d, 2n), 0.0), 0), 0.0), 0)
    case _:
      n.sum(c, (n.put(c, A.new(~F32, d, 31n, 0.0), 0n), 0.0), 0n)

def run(+m: String, +d: Nat) -> F32:
  run.k(code(m), d, A.pow2(d))

# the mode and the depth from the command line
def args(xs: List<String>) -> String & Nat:
  match xs:
    case Con{p, Con{m, Con{d, r}}}:
      (m, U32.to_nat(Maybe.default(&2, U32, U32.read(d), 20)))
    case _:
      ("base", 20n)

def say(r: String & Nat) -> IO(Unit):
  (+m, +d) = r
  IO.print(m ++ " " ++ U32.show(F32.bits(run(m, d))))

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), xs => say(args(xs)))

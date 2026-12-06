import Base

# `!` calls on arrays, records and pairs, small: what the GPU lane's
# expansion must keep in order. Each line of the answer is one case;
# f32.sh runs it on the CPU, with the device's code (--gpu sim) at the
# default lanes and at 4 (then the forks themselves are tasks), and
# against upstream's binary.

# cell i gets 1.0 more
def bump.at(+i: U32, r: Array<F32> & F32) -> Array<F32>:
  (s, +x) = r
  Array.set(F32, s, i, F32.add(x, 1.0))

# n times
def bump(n: Nat, +i: U32, s: Array<F32>) -> Array<F32>:
  match n:
    case 0n:
      s
    case 1n+p:
      bump(p, i, bump.at(i, Array.get(F32, s, i)))

def join2(x: Array<F32>, y: Array<F32>) -> Array<F32>:
  Array.join(F32, x, y)

# two lanes, on cells i and j; then the same task as the first lane's,
# twice, one after the other: cell i ends 3n up, cell j n up
def both(+n: Nat, +i: U32, +j: U32, fs: Array<F32> & Array<F32>) -> Array<F32>:
  (s0, s1) = fs
  x y = bump(n, i, s0) bump(n, j, s1)
  bump(n, i, bump(n, i, join2(x, y)))

# one lane once and the other twice, then the other's task once more
# after the join: cell i ends n up, cell j 3n up
def late(+n: Nat, +i: U32, +j: U32, fs: Array<F32> & Array<F32>) -> Array<F32>:
  (s0, s1) = fs
  x y = bump(n, i, s0) bump(n, j, bump(n, j, s1))
  bump(n, j, join2(x, y))

# the sum of n cells from i, in order
def tot.st(+acc: F32, r: Array<F32> & F32) -> Array<F32> & F32:
  (s, +x) = r
  (s, F32.add(acc, x))

def tot.at(+i: U32, r: Array<F32> & F32) -> Array<F32> & F32:
  (s, +acc) = r
  tot.st(acc, Array.get(F32, s, i))

def tot(n: Nat, +i: U32, r: Array<F32> & F32) -> Array<F32> & F32:
  match n:
    case 0n:
      r
    case 1n+p:
      tot(p, U32.inc(i), tot.at(i, r))

def tots.fin(a: Array<F32> & F32, b: Array<F32> & F32) -> Array<F32> & F32:
  (s0, +x) = a
  (s1, +y) = b
  (Array.join(F32, s0, s1), F32.add(x, y))

# two lanes that each answer the array and a number
def tots(+n: Nat, fs: Array<F32> & Array<F32>) -> Array<F32> & F32:
  (s0, s1) = fs
  a b = tot(n, 0, (s0, 0.0)) tot(n, U32.from_nat(n), (s1, 0.0))
  tots.fin(a, b)

# a record as a task's answer: the least and the most of n numbers made from their places
type MM is Data:
  MM{lo: F32, hi: F32}

def mm.up(+x: F32, m: MM) -> MM:
  match m:
    case MM{lo, hi}:
      MM{F32.min(lo, x), F32.max(hi, x)}

def mm(n: Nat, +i: U32, +m: MM) -> MM:
  match n:
    case 0n:
      m
    case 1n+p:
      mm(p, U32.inc(i), mm.up(U32.to_f32(U32.and(U32.mul(i, 2654435761), 4095)), m))

def mm.join(a: MM, b: MM) -> MM:
  match a b:
    case MM{l0, h0} MM{l1, h1}:
      MM{F32.min(l0, l1), F32.max(h0, h1)}

# 2^k leaves of w numbers each, from lo
def mms(+k: Nat, +lo: U32, +w: U32) -> MM:
  match k:
    case 0n:
      mm(U32.to_nat(w), lo, MM{1000000.0, 0.0})
    case 1n+p:
      a b = mms(p, lo, w) mms(p, U32.add(lo, U32.shln(w, p)), w)
      mm.join(a, b)

def cell(r: Array<F32> & F32) -> Array<F32> & U32:
  (s, +x) = r
  (s, F32.to_u32(x))

def say(+name: String, r: Array<F32> & U32) -> IO(Array<F32>):
  (s, x) = r
  do IO<Array<F32>>:
    IO.print(name ++ " " ++ U32.show(x))
    return s

def say.f(+name: String, r: Array<F32> & F32) -> IO(Array<F32>):
  (s, +x) = r
  do IO<Array<F32>>:
    IO.print(name ++ " " ++ U32.show(F32.bits(x)))
    return s

def mm.show(m: MM) -> String:
  match m:
    case MM{+lo, +hi}:
      U32.show(F32.to_u32(lo)) ++ " " ++ U32.show(F32.to_u32(hi))

def main() -> IO(Unit):
  do IO<Unit>:
    s0 : Array<F32> <- IO.pure(Array<F32>, Array.new(F32, 6n, 0.0))
    s1 : Array<F32> <- IO.pure(Array<F32>, both!(100n, 3, 5, Array.fork(F32, s0)))
    s2 : Array<F32> <- say("both, cell 3 (300)", cell(Array.get(F32, s1, 3)))
    s3 : Array<F32> <- say("both, cell 5 (100)", cell(Array.get(F32, s2, 5)))
    s4 : Array<F32> <- IO.pure(Array<F32>, late!(10n, 7, 9, Array.fork(F32, s3)))
    s5 : Array<F32> <- say("late, cell 7 (10)", cell(Array.get(F32, s4, 7)))
    s6 : Array<F32> <- say("late, cell 9 (30)", cell(Array.get(F32, s5, 9)))
    s7 : Array<F32> <- say.f("tots (the bits of 440.0)", tots!(32n, Array.fork(F32, s6)))
    s8 : Array<F32> <- say("after tots, cell 3 (300)", cell(Array.get(F32, s7, 3)))
    IO.print("mms " ++ mm.show(mms!(6n, 0, 100)))

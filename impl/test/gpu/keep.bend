import Base

# An array the device keeps from one `!` to the next (8 MB: four chunks
# of 2 MB; cell 3 is in the first, 600000 in the second, 1100000 in the
# third, 2000000 in the fourth). Between the calls the host reads some
# cells and writes others, so each call finds chunks that are the host's
# and chunks that are the device's; the tasks add to a cell (run twice,
# or on cells that are not the call's, they give another number) and a
# call has three rounds, so a round that fails late leaves the device's
# cells changed. mock.sh runs it with each of the device's calls failing
# in turn; each line of the answer is one case.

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

# two lanes, on cells i and j; then the first lane's task twice more,
# one after the other: cell i ends 3n up, cell j n up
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

# the first lane twice and the other once: cell i ends 2n up, cell j n
# up (the first lane's second task is met, in the expansion after the
# first round, before the other lane's task, which that round answered)
def early(+n: Nat, +i: U32, +j: U32, fs: Array<F32> & Array<F32>) -> Array<F32>:
  (s0, s1) = fs
  x y = bump(n, i, bump(n, i, s0)) bump(n, j, s1)
  join2(x, y)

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

# two lanes that each read n cells, from i and from j, and answer the
# array and the sum (with no `!`: two threads here, each touching a
# chunk the device has)
def tots(+n: Nat, +i: U32, +j: U32, fs: Array<F32> & Array<F32>) -> Array<F32> & F32:
  (s0, s1) = fs
  a b = tot(n, i, (s0, 0.0)) tot(n, j, (s1, 0.0))
  tots.fin(a, b)

def cell(r: Array<F32> & F32) -> Array<F32> & U32:
  (s, +x) = r
  (s, F32.to_u32(x))

def say(+name: String, r: Array<F32> & U32) -> IO(Array<F32>):
  (s, x) = r
  do IO<Array<F32>>:
    IO.print(name ++ " " ++ U32.show(x))
    return s

def main() -> IO(Unit):
  do IO<Unit>:
    s0 : Array<F32> <- IO.pure(Array<F32>, Array.new(F32, 21n, 0.0))
    s1 : Array<F32> <- IO.pure(Array<F32>, both!(100n, 3, 600000, Array.fork(F32, s0)))
    s2 : Array<F32> <- say("first call, cell 3 (300)", cell(Array.get(F32, s1, 3)))
    s3 : Array<F32> <- IO.pure(Array<F32>, bump(5n, 1100000, s2))
    s4 : Array<F32> <- IO.pure(Array<F32>, late!(10n, 1100000, 2000000, Array.fork(F32, s3)))
    s5 : Array<F32> <- IO.pure(Array<F32>, both!(7n, 600000, 2000000, Array.fork(F32, s4)))
    s6 : Array<F32> <- say("two threads, cells 3 and 2000000 (337)", cell(tots(8n, 0, 1999996, Array.fork(F32, s5))))
    s7 : Array<F32> <- say("third call, cell 600000 (121)", cell(Array.get(F32, s6, 600000)))
    s8 : Array<F32> <- say("host and second call, cell 1100000 (15)", cell(Array.get(F32, s7, 1100000)))
    s9 : Array<F32> <- IO.pure(Array<F32>, bump(2n, 2000000, s8))
    sa : Array<F32> <- IO.pure(Array<F32>, late!(4n, 3, 1100000, Array.fork(F32, s9)))
    sb : Array<F32> <- say("fourth call, cell 3 (304)", cell(Array.get(F32, sa, 3)))
    sc : Array<F32> <- say("fourth call, cell 1100000 (27)", cell(Array.get(F32, sb, 1100000)))
    sd : Array<F32> <- say("host after third call, cell 2000000 (39)", cell(Array.get(F32, sc, 2000000)))
    se : Array<F32> <- say("cell 600000 again (121)", cell(Array.get(F32, sd, 600000)))
    sf : Array<F32> <- IO.pure(Array<F32>, early!(6n, 600000, 3, Array.fork(F32, se)))
    sg : Array<F32> <- say("fifth call, cell 600000 (133)", cell(Array.get(F32, sf, 600000)))
    sh : Array<F32> <- say("fifth call, cell 3 (310)", cell(Array.get(F32, sg, 3)))
    IO.print("done")

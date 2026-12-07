import Base

def dot.fin(+acc: F32, r: Array<F32> & F32) -> Array<F32> & F32:
  (s, x) = r
  (s, F32.add(acc, F32.mul(x, 1.5)))

def dot.st(+i: U32, r: Array<F32> & F32) -> Array<F32> & F32:
  (s, +acc) = r
  dot.fin(acc, Array.get(F32, s, i))

def dot(n: Nat, +i: U32, r: Array<F32> & F32) -> Array<F32> & F32:
  match n:
    case 0n:
      r
    case 1n+p:
      dot(p, U32.inc(i), dot.st(i, r))

def fill(n: Nat, +i: U32, s: Array<F32>) -> Array<F32>:
  match n:
    case 0n:
      s
    case 1n+p:
      fill(p, U32.inc(i), Array.set(F32, s, i, F32.mul(U32.to_f32(i), 0.25)))

def snd(r: Array<F32> & F32) -> F32:
  (s, x) = r
  x

def main() -> IO(Unit):
  IO.print(F32.show(snd(dot(1024n, 0, (fill(1024n, 0, Array.new(F32, 10n, 0.0)), 0.0)))))

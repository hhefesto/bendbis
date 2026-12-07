import Base
import ../../Spec.bend as S
import ../Kernel.bend as Kn
import ../proof/Closed.bend as Cl

# The law `erased`, run: books made from a number, of three defs each,
# closed and with affine live parts (what the proof asks of a book, less
# its types: a book need not be well typed here), every def run on one
# lane step by step beside its erasure. ErasedRun FROM COUNT STEPS prints
# how many of the COUNT books from FROM on were closed and affine, how
# many answers were compared, and the books where two answers differ.

def nx(s: U32) -> U32:
  (s * 1664525 + 1013904223 : U32)

def low(s: U32, n: U32) -> U32:
  ((s >> 16n) % n : U32)

def ch(s: U32) -> Nat:
  U32.to_nat(low(s, 24))

def sa(s: U32) -> U32:
  nx((s + 2654435769 : U32))

def sb(s: U32) -> U32:
  nx((s * 3 + 40503 : U32))

def sc(s: U32) -> U32:
  nx((s * 5 + 2246822519 : U32))

def q.pick(n: Nat) -> S.Q:
  match n:
    case 0n:
      S.Q0{}
    case 1n:
      S.Q0{}
    case 2n:
      S.Q2{}
    case k:
      S.Q1{}

def qq(s: U32) -> S.Q:
  q.pick(U32.to_nat(low(nx(nx(s)), 6)))

def var.go(none: Bool, +nv: U32, s: U32) -> S.Tm:
  match none:
    case True{}:
      S.Lab{U32.to_nat(low(s, 3))}
    case False{}:
      S.Var{U32.to_nat(low(s, nv))}

def var(+nv: U32, s: U32) -> S.Tm:
  var.go(U32.is_eq(nv, 0), nv, s)

def leaf(c: Nat, +nv: U32, +nd: U32, +s: U32) -> S.Tm:
  match c:
    case 0n:
      S.Rfl{}
    case 1n:
      S.Efq{}
    case 2n:
      S.Ref{U32.to_nat(low(nx(s), nd))}
    case 3n:
      S.Ref{U32.to_nat(low(nx(s), nd))}
    case 4n:
      S.Lab{U32.to_nat(low(nx(s), 3))}
    case 5n:
      S.Lab{U32.to_nat(low(nx(s), 3))}
    case 6n:
      S.Lab{U32.to_nat(low(nx(s), 3))}
    case 7n:
      S.Enu{[0n, 1n]}
    case k:
      var(nv, nx(s))

# A term from a number: d is the depth left, c what this node is, nv how
# many variables are bound here, nd how many defs the book has.
def gen(+d: Nat, c: Nat, +nv: U32, +nd: U32, +s: U32) -> S.Tm:
  match d c:
    case 0n k:
      leaf(k, nv, nd, s)
    case 1n+p 0n:
      S.Lam{qq(s), gen(p, ch(sa(s)), (nv + 1 : U32), nd, sa(s))}
    case 1n+p 1n:
      S.Lam{qq(s), gen(p, ch(sa(s)), (nv + 1 : U32), nd, sa(s))}
    case 1n+p 2n:
      S.Lam{qq(s), gen(p, ch(sa(s)), (nv + 1 : U32), nd, sa(s))}
    case 1n+p 3n:
      S.Lam{qq(s), gen(p, ch(sa(s)), (nv + 1 : U32), nd, sa(s))}
    case 1n+p 4n:
      S.Ap{qq(s), gen(p, ch(sa(s)), nv, nd, sa(s)), gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 5n:
      S.Ap{qq(s), gen(p, ch(sa(s)), nv, nd, sa(s)), gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 6n:
      S.Ap{qq(s), gen(p, ch(sa(s)), nv, nd, sa(s)), gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 7n:
      S.Ap{qq(s), gen(p, ch(sa(s)), nv, nd, sa(s)), var(nv, sb(s))}
    case 1n+p 8n:
      S.Ap{qq(s), gen(p, ch(sa(s)), nv, nd, sa(s)), var(nv, sb(s))}
    case 1n+p 9n:
      S.Ap{qq(s), gen(p, ch(sa(s)), nv, nd, sa(s)), var(nv, sb(s))}
    case 1n+p 10n:
      S.Let{qq(s), gen(p, ch(sa(s)), nv, nd, sa(s)), gen(p, ch(sb(s)), (nv + 1 : U32), nd, sb(s))}
    case 1n+p 11n:
      S.Let{qq(s), var(nv, sa(s)), gen(p, ch(sb(s)), (nv + 1 : U32), nd, sb(s))}
    case 1n+p 12n:
      S.Tup{qq(s), gen(p, ch(sa(s)), nv, nd, sa(s)), gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 13n:
      S.Tup{qq(s), var(nv, sa(s)), gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 14n:
      S.Prj{gen(p, ch(sa(s)), nv, nd, sa(s))}
    case 1n+p 15n:
      S.Mat{U32.to_nat(low(nx(s), 3)), gen(p, ch(sa(s)), nv, nd, sa(s)), gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 16n:
      S.Mat{U32.to_nat(low(nx(s), 3)), gen(p, ch(sa(s)), nv, nd, sa(s)), S.Efq{}}
    case 1n+p 17n:
      S.Ann{gen(p, ch(sa(s)), nv, nd, sa(s)), gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 18n:
      S.Rwt{gen(p, ch(sa(s)), nv, nd, sa(s)), S.Rfl{}, gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 19n:
      S.Min{gen(p, ch(sa(s)), nv, nd, sa(s)), gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 20n:
      S.Ap{qq(s), S.Ref{U32.to_nat(low(nx(s), nd))}, gen(p, ch(sa(s)), nv, nd, sa(s))}
    case 1n+p 21n:
      S.Ap{qq(s), S.Ap{qq(sa(s)), S.Ref{U32.to_nat(low(nx(s), nd))}, gen(p, ch(sa(s)), nv, nd, sa(s))}, gen(p, ch(sb(s)), nv, nd, sb(s))}
    case 1n+p 22n:
      S.Ap{S.Q0{}, S.Lam{S.Q0{}, gen(p, ch(sa(s)), (nv + 1 : U32), nd, sa(s))}, var(nv, sb(s))}
    case 1n+p k:
      leaf(k, nv, nd, s)

def dep(s: U32) -> Nat:
  U32.to_nat((low(s, 4) + 2 : U32))

def def.of(+s: U32) -> S.Def:
  S.Def{S.Rfl{}, gen(dep(sc(s)), ch(s), 0, 3, s)}

def book(+s: U32) -> S.Book:
  [def.of(sa(s)), def.of(sb(s)), def.of(sc(s))]

def closed(bk: S.Book) -> Bool:
  match bk:
    case Nil{}:
      True{}
    case Con{S.Def{T, v}, r}:
      Bool.and(Cl.cl(v, 0n), closed(r))

def affine(bk: S.Book) -> Bool:
  match bk:
    case Nil{}:
      True{}
    case Con{S.Def{T, v}, r}:
      Bool.and(S.affine(v), affine(r))

def out.eq(a: Maybe<&2, S.Tm>, b: Maybe<&2, S.Tm>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{x} Some{y}:
      Kn.teq(x, y)
    case x y:
      False{}

def same.at(+bk: S.Book, +eb: S.Book, +n: Nat, +k: Nat) -> Bool:
  out.eq(S.erase.out(S.eval(False{}, n, bk, S.Ref{k})), S.erase.out(S.eval(False{}, n, eb, S.Ref{k})))

# Every def of the book answers as its erasure does, within each number of
# steps up to n.
def same.to(+bk: S.Book, +eb: S.Book, +n: Nat) -> Bool:
  match n:
    case 0n:
      Bool.and(same.at(bk, eb, 0n, 0n), Bool.and(same.at(bk, eb, 0n, 1n), same.at(bk, eb, 0n, 2n)))
    case 1n+m:
      Bool.and(Bool.and(same.at(bk, eb, 1n+m, 0n), Bool.and(same.at(bk, eb, 1n+m, 1n), same.at(bk, eb, 1n+m, 2n))), same.to(bk, eb, m))

def is.some(o: Maybe<&2, S.Tm>) -> Bool:
  match o:
    case None{}:
      False{}
    case Some{t}:
      True{}

# A book that some def of answers in, within n steps, having stepped.
def moves(+bk: S.Book, +n: Nat) -> Bool:
  Bool.and(Bool.or(is.some(S.eval(False{}, n, bk, S.Ref{0n})), Bool.or(is.some(S.eval(False{}, n, bk, S.Ref{1n})), is.some(S.eval(False{}, n, bk, S.Ref{2n})))),
    Bool.not(Bool.and(is.some(S.eval(False{}, 1n, bk, S.Ref{0n})), Bool.and(is.some(S.eval(False{}, 1n, bk, S.Ref{1n})), is.some(S.eval(False{}, 1n, bk, S.Ref{2n}))))))

type Tally is Data:
  Tally{+books: U32, +moved: U32, +bad: List<&2, U32>}

def one.same(same: Bool, mv: Bool, s: U32, b: U32, m: U32, bad: List<&2, U32>) -> Tally:
  match same mv:
    case True{} True{}:
      Tally{b, (m + 1 : U32), bad}
    case True{} False{}:
      Tally{b, m, bad}
    case False{} x:
      Tally{b, m, s <> bad}

def one.fit(fit: Bool, +bk: S.Book, +n: Nat, +s: U32, t: Tally) -> Tally:
  match fit t:
    case False{} u:
      u
    case True{} Tally{b, m, bad}:
      one.same(same.to(bk, S.erase.book(bk), n), moves(bk, n), s, (b + 1 : U32), m, bad)

def scan(c: Nat, +s: U32, +n: Nat, t: Tally) -> Tally:
  match c:
    case 0n:
      t
    case 1n+d:
      scan(d, (s + 1 : U32), n, one.fit(Bool.and(closed(book(s)), affine(book(s))), book(s), n, s, t))

def show.bad(bad: List<&2, U32>) -> String:
  match bad:
    case Nil{}:
      ""
    case Con{s, r}:
      " " ++ U32.show(s) ++ show.bad(r)

def report(t: Tally) -> IO(Unit):
  match t:
    case Tally{b, m, bad}:
      IO.print("closed and affine: " ++ U32.show(b) ++ "; of them a def answers after stepping: " ++ U32.show(m) ++ "; differ:" ++ show.bad(bad))

def main2(args: List<String>) -> IO(Unit):
  match args:
    case Con{a0, Con{from, Con{count, Con{steps, r}}}}:
      report(scan(Maybe.default(&2, Nat, Nat.read(count), 0n), Maybe.default(&2, U32, U32.read(from), 0), Maybe.default(&2, Nat, Nat.read(steps), 0n), Tally{0, 0, []}))
    case o:
      IO.print("usage: ErasedRun FROM COUNT STEPS")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    main2(args)

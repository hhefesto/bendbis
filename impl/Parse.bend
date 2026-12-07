import Base
import ./Lex.bend as L
import ./Ast.bend as A

# The reader, second half: tokens to a tree of brackets and blocks, and
# the tree to declarations. Every recursion is on a list or counts down a
# fuel (a depth, never more than the tokens there are); a syntax error is
# an EErr, PErr or DErr inside what is returned.

# Token trees
# -----------

# A token, or a group: 0 (..), 1 [..], 2 {..}, 3 <..>, 4 a block.
type TT is Data:
  T{+t: L.Tok}
  G{+k: Nat, +xs: List<&2, TT>}

type Fr is Data:
  Fr{+k: Nat, +sv: List<&2, TT>}

type TS is Data:
  TS{+cur: List<&2, TT>, +stk: List<&2, Fr>}

# 0 a plain token, 6 a closer, 1 + its kind an opener
def tr.kind(t: L.Tok) -> Nat:
  match t:
    case L.TLP{}:
      1n
    case L.TLB{}:
      2n
    case L.TLC{}:
      3n
    case L.TLA{}:
      4n
    case L.TIn{}:
      5n
    case L.TRP{}:
      6n
    case L.TRB{}:
      6n
    case L.TRC{}:
      6n
    case L.TRA{}:
      6n
    case L.TOut{}:
      6n
    case o:
      0n

def tr.step(k: Nat, t: L.Tok, st: TS) -> TS:
  match k st:
    case 0n TS{cur, stk}:
      TS{Con{T{t}, cur}, stk}
    case 6n TS{cur, Con{Fr{j, sv}, stk}}:
      TS{Con{G{j, List.reverse(&2, TT, cur)}, sv}, stk}
    case 6n TS{cur, Nil{}}:
      TS{Con{T{L.TErr{}}, cur}, Nil{}}
    case 1n+j TS{cur, stk}:
      TS{Nil{}, Con{Fr{j, cur}, stk}}

def tree.go(toks: List<&2, L.Tok>, st: TS) -> TS:
  match toks:
    case Nil{}:
      st
    case Con{+t, r}:
      tree.go(r, tr.step(tr.kind(t), t, st))

def tree.fin(st: TS) -> List<&2, TT>:
  match st:
    case TS{cur, Nil{}}:
      List.reverse(&2, TT, cur)
    case TS{cur, Con{h, t}}:
      [T{L.TErr{}}]

def tree(toks: List<&2, L.Tok>) -> List<&2, TT>:
  tree.fin(tree.go(toks, TS{Nil{}, Nil{}}))

# Accessors
# ---------

# A token's number: the ones matched on come first.
def tc(t: L.Tok) -> Nat:
  match t:
    case L.TName{s}:
      1n
    case L.TNum{n}:
      2n
    case L.TNat{n}:
      3n
    case L.TNatP{n}:
      4n
    case L.TChr{c}:
      5n
    case L.TStr{s}:
      6n
    case L.THole{s}:
      7n
    case L.TRfl{}:
      8n
    case L.TFat{}:
      14n
    case L.TCol{}:
      15n
    case L.TArr{}:
      16n
    case L.TAt{}:
      17n
    case L.TAmp{}:
      18n
    case L.TPls{}:
      19n
    case L.TMin{}:
      20n
    case L.TCom{}:
      21n
    case L.TSemi{}:
      22n
    case L.TNl{}:
      23n
    case L.TEq{}:
      24n
    case L.TEqEq{}:
      25n
    case L.TNe{}:
      26n
    case L.TBack{}:
      27n
    case L.TCons{}:
      28n
    case L.TMeet{}:
      29n
    case L.TAmpOp{}:
      30n
    case L.TBarOp{}:
      31n
    case L.TPct{}:
      32n
    case L.TBang{}:
      33n
    case L.TTil{}:
      34n
    case L.TFlt{s}:
      36n
    case L.TImp{s}:
      35n
    case L.TOp{k}:
      Nat.add(40n, k)
    case o:
      38n

# a group's number is 9 + its kind
def code(x: TT) -> Nat:
  match x:
    case T{t}:
      tc(t)
    case G{k, xs}:
      Nat.add(9n, k)

def tk.nm(t: L.Tok) -> String:
  match t:
    case L.TName{s}:
      s
    case L.TStr{s}:
      s
    case L.THole{s}:
      s
    case L.TImp{s}:
      s
    case L.TFlt{s}:
      s
    case L.TF64{s}:
      s
    case o:
      ""

def tk.nv(t: L.Tok) -> Nat:
  match t:
    case L.TNum{n}:
      n
    case L.TNat{n}:
      n
    case L.TNatP{n}:
      n
    case L.TChr{c}:
      c
    case o:
      0n

def nm(x: TT) -> String:
  match x:
    case T{t}:
      tk.nm(t)
    case G{k, xs}:
      ""

def nv(x: TT) -> Nat:
  match x:
    case T{t}:
      tk.nv(t)
    case G{k, xs}:
      0n

def gi(x: TT) -> List<&2, TT>:
  match x:
    case T{t}:
      Nil{}
    case G{k, xs}:
      xs

def tok(x: TT) -> L.Tok:
  match x:
    case T{t}:
      t
    case G{k, xs}:
      L.TErr{}

def at(xs: List<&2, TT>, i: Nat) -> TT:
  match xs i:
    case Nil{} j:
      T{L.TErr{}}
    case Con{h, t} 0n:
      h
    case Con{h, t} 1n+p:
      at(t, p)

def ca(xs: List<&2, TT>, i: Nat) -> Nat:
  code(at(xs, i))

def len(xs: List<&2, TT>) -> Nat:
  List.length(&2, TT, xs)

def take(xs: List<&2, TT>, n: Nat) -> List<&2, TT>:
  List.take(&2, TT, xs, n)

def drop(xs: List<&2, TT>, n: Nat) -> List<&2, TT>:
  List.drop(&2, TT, xs, n)

# the items from i up to j
def slice(xs: List<&2, TT>, +i: Nat, j: Nat) -> List<&2, TT>:
  take(drop(xs, i), Nat.sub(j, i))

def eq(a: Nat, b: Nat) -> Bool:
  Nat.is_eq(a, b)

# 1 + the place of the first item numbered c, or 0
def fidx.go(xs: List<&2, TT>, +c: Nat, +i: Nat, +best: Nat) -> Nat:
  match xs:
    case Nil{}:
      best
    case Con{h, t}:
      fidx.go(t, c, 1n+i, Bool.pick(Nat, Bool.and(eq(best, 0n), eq(code(h), c)), 1n+i, best))

def fidx(xs: List<&2, TT>, c: Nat) -> Nat:
  fidx.go(xs, c, 0n, 0n)

# 1 + the place of the last one, or 0
def lidx.go(xs: List<&2, TT>, +c: Nat, +i: Nat, best: Nat) -> Nat:
  match xs:
    case Nil{}:
      best
    case Con{h, t}:
      lidx.go(t, c, 1n+i, Bool.pick(Nat, eq(code(h), c), 1n+i, best))

def lidx(xs: List<&2, TT>, c: Nat) -> Nat:
  lidx.go(xs, c, 0n, 0n)

# 1 + the place of the first name s, or 0
def nidx.go(xs: List<&2, TT>, +s: String, +i: Nat, +best: Nat) -> Nat:
  match xs:
    case Nil{}:
      best
    case Con{h, t}:
      nidx.go(t, s, 1n+i, Bool.pick(Nat, Bool.and(eq(best, 0n), String.eq(nm(h), s)), 1n+i, best))

def nidx(xs: List<&2, TT>, s: String) -> Nat:
  nidx.go(xs, s, 0n, 0n)

def has(xs: List<&2, TT>, c: Nat) -> Bool:
  Nat.is_gt(fidx(xs, c), 0n)

# Splitting
# ---------

def sp.cur(hit: Bool, h: TT, cur: List<&2, TT>) -> List<&2, TT>:
  match hit:
    case True{}:
      Nil{}
    case False{}:
      Con{h, cur}

def sp.acc(hit: Bool, cur: List<&2, TT>, acc: List<&2, List<&2, TT>>) -> List<&2, List<&2, TT>>:
  match hit:
    case True{}:
      Con{List.reverse(&2, TT, cur), acc}
    case False{}:
      acc

def sp.fin(cur: List<&2, TT>, acc: List<&2, List<&2, TT>>) -> List<&2, List<&2, TT>>:
  match cur acc:
    case Nil{} Nil{}:
      Nil{}
    case c a:
      List.reverse(&2, List<&2, TT>, Con{List.reverse(&2, TT, c), a})

# xs cut at every item numbered c (which is dropped)
def split.go(xs: List<&2, TT>, +c: Nat, +cur: List<&2, TT>, acc: List<&2, List<&2, TT>>) -> List<&2, List<&2, TT>>:
  match xs:
    case Nil{}:
      sp.fin(cur, acc)
    case Con{+h, t}:
      split.go(t, c, sp.cur(eq(code(h), c), h, cur), sp.acc(eq(code(h), c), cur, acc))

def commas(xs: List<&2, TT>) -> List<&2, List<&2, TT>>:
  split.go(xs, 21n, Nil{}, Nil{})

# xs cut after every (..) group: the calls of a parallel let
def ca.cur(hit: Bool, h: TT, cur: List<&2, TT>) -> List<&2, TT>:
  match hit:
    case True{}:
      Nil{}
    case False{}:
      Con{h, cur}

def calls.go(xs: List<&2, TT>, +cur: List<&2, TT>, acc: List<&2, List<&2, TT>>) -> List<&2, List<&2, TT>>:
  match xs:
    case Nil{}:
      List.reverse(&2, List<&2, TT>, acc)
    case Con{+h, t}:
      calls.go(t, ca.cur(eq(code(h), 9n), h, cur), sp.acc(eq(code(h), 9n), Con{h, cur}, acc))

def calls(xs: List<&2, TT>) -> List<&2, List<&2, TT>>:
  calls.go(xs, Nil{}, Nil{})

# Lines
# -----

# A logical line and the block under it.
type Ln is Data:
  Ln{+xs: List<&2, TT>, +blk: List<&2, TT>}

type LS is Data:
  LS{+cur: List<&2, TT>, +acc: List<&2, Ln>}

def ln.kind(x: TT) -> Nat:
  match x:
    case T{L.TNl{}}:
      1n
    case T{L.TSemi{}}:
      1n
    case G{4n, xs}:
      2n
    case o:
      0n

def ln.step(k: Nat, +x: TT, st: LS) -> LS:
  match k st:
    case 0n LS{cur, acc}:
      LS{Con{x, cur}, acc}
    case 1n LS{Nil{}, acc}:
      LS{Nil{}, acc}
    case 1n LS{Con{h, t}, acc}:
      LS{Nil{}, Con{Ln{List.reverse(&2, TT, Con{h, t}), Nil{}}, acc}}
    case j LS{cur, Con{Ln{xs, b}, acc}}:
      LS{cur, Con{Ln{xs, gi(x)}, acc}}
    case j LS{cur, Nil{}}:
      LS{cur, Nil{}}

def lines.go(xs: List<&2, TT>, st: LS) -> LS:
  match xs:
    case Nil{}:
      st
    case Con{+h, t}:
      lines.go(t, ln.step(ln.kind(h), h, st))

def lines.fin(st: LS) -> List<&2, Ln>:
  match st:
    case LS{cur, acc}:
      List.reverse(&2, Ln, acc)

def lines(xs: List<&2, TT>) -> List<&2, Ln>:
  lines.fin(ln.step(1n, T{L.TNl{}}, lines.go(xs, LS{Nil{}, Nil{}})))

# Operators
# ---------

def prec.op(k: Nat) -> Nat:
  match k:
    case 1n:
      14n
    case 2n:
      14n
    case 3n:
      15n
    case 4n:
      15n
    case 5n:
      15n
    case 6n:
      8n
    case 7n:
      8n
    case 8n:
      8n
    case 9n:
      8n
    case 10n:
      5n
    case 11n:
      4n
    case 12n:
      7n
    case 13n:
      12n
    case 14n:
      10n
    case 15n:
      11n
    case 16n:
      13n
    case 17n:
      13n
    case j:
      0n

# how loosely an operator binds, 1 the loosest; 0 for what is none
def prec.tok(t: L.Tok) -> Nat:
  match t:
    case L.TArr{}:
      1n
    case L.TBarOp{}:
      2n
    case L.TAmpOp{}:
      3n
    case L.TCons{}:
      6n
    case L.TMeet{}:
      9n
    case L.TOp{k}:
      prec.op(k)
    case o:
      0n

def prec(x: TT) -> Nat:
  match x:
    case T{t}:
      prec.tok(t)
    case G{k, xs}:
      0n

# -> | & <> ++ group to the right, the rest to the left
def right(+p: Nat) -> Bool:
  Bool.or(Nat.is_le(p, 3n), Bool.or(eq(p, 6n), eq(p, 7n)))

type LB is Data:
  LB{+bl: Nat, +bi: Nat}

def low.pick(c: Bool, p: Nat, i: Nat, bl: Nat, bi: Nat) -> LB:
  match c:
    case True{}:
      LB{p, i}
    case False{}:
      LB{bl, bi}

def low.up(+p: Nat, i: Nat, st: LB) -> LB:
  match st:
    case LB{+bl, bi}:
      low.pick(Bool.and(Nat.is_gt(p, 0n), Bool.or(eq(bl, 0n), Bool.or(Nat.is_lt(p, bl), Bool.and(eq(p, bl), Bool.not(right(p)))))), p, i, bl, bi)

def low.go(xs: List<&2, TT>, +i: Nat, st: LB) -> LB:
  match xs:
    case Nil{}:
      st
    case Con{h, t}:
      low.go(t, 1n+i, low.up(prec(h), i, st))

# the operator of xs that binds the loosest, and its place
def low(xs: List<&2, TT>) -> LB:
  low.go(xs, 0n, LB{0n, 0n})

def lb.l(b: LB) -> Nat:
  match b:
    case LB{bl, bi}:
      bl

def lb.i(b: LB) -> Nat:
  match b:
    case LB{bl, bi}:
      bi

# Forms
# -----

# A float literal: the F32 nearest the decimal, as Base's F32.read takes
# it (so a literal is what upstream's is), its 32 bits as a number. One
# with no finite F32 is refused, as upstream refuses it.
def flt.fin(+n: U32) -> A.Ex:
  Bool.pick(A.Ex, U32.is_eq(U32.and(n, 2139095040), 2139095040), A.EErr{"a float literal with a finite f32 value"}, A.EFlt{U32.to_nat(n)})

def flt.of(m: Maybe<&2, F32>) -> A.Ex:
  match m:
    case None{}:
      A.EErr{"a float literal"}
    case Some{x}:
      flt.fin(F32.bits(x))

def flt.ex(s: String) -> A.Ex:
  flt.of(F32.read(s))

# What a run of items is: its form's number k, and the pieces it is made
# of (a name s, a number n, a token t, three runs a, b and c).
type Fm is Data:
  Fm{+k: Nat, +s: String, +n: Nat, +t: L.Tok, +a: List<&2, TT>, +b: List<&2, TT>, +c: List<&2, TT>}

def fm0(k: Nat, s: String, n: Nat, a: List<&2, TT>, b: List<&2, TT>, c: List<&2, TT>) -> Fm:
  Fm{k, s, n, L.TErr{}, a, b, c}

def fm.err(s: String) -> Fm:
  fm0(0n, s, 0n, Nil{}, Nil{}, Nil{})

# (@x:A -> B), (@-x:A -> B), (@+x:A -> B) and (&x:A -> B): the colon is
# a binder's, not that of operators at a type
def par.bind(+xs: List<&2, TT>) -> Bool:
  Bool.and(Nat.is_gt(fidx(xs, 16n), 0n),
    Bool.or(Bool.and(eq(ca(xs, 0n), 17n), Bool.and(eq(ca(xs, 1n), 1n), eq(ca(xs, 2n), 15n))),
    Bool.or(Bool.and(Bool.and(eq(ca(xs, 0n), 17n), Bool.or(eq(ca(xs, 1n), 19n), eq(ca(xs, 1n), 20n))), Bool.and(eq(ca(xs, 2n), 1n), eq(ca(xs, 3n), 15n))),
      Bool.and(eq(ca(xs, 0n), 18n), Bool.and(eq(ca(xs, 1n), 1n), eq(ca(xs, 2n), 15n))))))

# (..): statements, a tuple, operators at a type, or just brackets
def fm.par(+xs: List<&2, TT>) -> Fm:
  +j = Bool.pick(Nat, par.bind(xs), 0n, lidx(xs, 15n))
  Bool.pick(Fm, Bool.or(has(xs, 22n), has(xs, 23n)), fm0(22n, "", 0n, xs, Nil{}, Nil{}),
    Bool.pick(Fm, has(xs, 21n), fm0(23n, "", 0n, xs, Nil{}, Nil{}),
      Bool.pick(Fm, Nat.is_gt(j, 0n), fm0(Bool.pick(Nat, Nat.is_gt(lb.l(low(take(xs, Nat.sub(j, 1n)))), 0n), 24n, 30n), nm(at(xs, j)), 0n, take(xs, Nat.sub(j, 1n)), Nil{}, Nil{}),
        fm0(25n, "", 0n, xs, Nil{}, Nil{}))))

# {..}: an equality, its negation, or an annotation
def fm.brc(+xs: List<&2, TT>) -> Fm:
  +j = lidx(xs, 15n)
  +l = take(xs, Nat.sub(j, 1n))
  +c = drop(xs, j)
  +e = fidx(l, 25n)
  +d = fidx(l, 26n)
  Bool.pick(Fm, eq(j, 0n), fm.err("a {..} with no type"),
    Bool.pick(Fm, Nat.is_gt(e, 0n), fm0(27n, "", 0n, take(l, Nat.sub(e, 1n)), drop(l, e), c),
      Bool.pick(Fm, Nat.is_gt(d, 0n), fm0(28n, "", 0n, take(l, Nat.sub(d, 1n)), drop(l, d), c),
        fm0(29n, "", 0n, l, Nil{}, c))))

def fm.one(c0: Nat, +x: TT) -> Fm:
  match c0:
    case 1n:
      fm0(15n, nm(x), 0n, Nil{}, Nil{}, Nil{})
    case 2n:
      fm0(16n, "", nv(x), Nil{}, Nil{}, Nil{})
    case 3n:
      fm0(17n, "", nv(x), Nil{}, Nil{}, Nil{})
    case 36n:
      fm0(31n, nm(x), 0n, Nil{}, Nil{}, Nil{})
    case 5n:
      fm0(18n, "", nv(x), Nil{}, Nil{}, Nil{})
    case 6n:
      fm0(19n, nm(x), 0n, Nil{}, Nil{}, Nil{})
    case 7n:
      fm0(20n, nm(x), 0n, Nil{}, Nil{}, Nil{})
    case 8n:
      fm0(21n, "", 0n, Nil{}, Nil{}, Nil{})
    case 9n:
      fm.par(gi(x))
    case 10n:
      fm0(26n, "", 0n, gi(x), Nil{}, Nil{})
    case 11n:
      fm.brc(gi(x))
    case j:
      fm.err("not an expression")

# a call's function: what precedes its arguments, less a '!'
def fm.init(+xs: List<&2, TT>, +n: Nat) -> List<&2, TT>:
  take(xs, Nat.sub(n, Bool.pick(Nat, eq(ca(xs, Nat.sub(n, 2n)), 33n), 2n, 1n)))

def fm.mk(f: Nat, +xs: List<&2, TT>, +n: Nat, +lo: Nat) -> Fm:
  match f:
    case 0n:
      fm.err("an expression is missing")
    case 1n:
      fm0(1n, nm(at(xs, 0n)), 1n, drop(xs, 2n), Nil{}, Nil{})
    case 2n:
      fm0(1n, nm(at(xs, 1n)), 2n, drop(xs, 3n), Nil{}, Nil{})
    case 3n:
      fm0(1n, nm(at(xs, 1n)), 0n, drop(xs, 3n), Nil{}, Nil{})
    case 4n:
      fm0(4n, "", nv(at(xs, 0n)), drop(xs, 1n), Nil{}, Nil{})
    case 5n:
      fm0(5n, nm(at(xs, 1n)), 1n, slice(xs, 3n, Nat.sub(fidx(xs, 16n), 1n)), drop(xs, fidx(xs, 16n)), Nil{})
    case 6n:
      fm0(5n, nm(at(xs, 2n)), 0n, slice(xs, 4n, Nat.sub(fidx(xs, 16n), 1n)), drop(xs, fidx(xs, 16n)), Nil{})
    case 7n:
      fm0(5n, nm(at(xs, 2n)), 2n, slice(xs, 4n, Nat.sub(fidx(xs, 16n), 1n)), drop(xs, fidx(xs, 16n)), Nil{})
    case 8n:
      fm0(8n, nm(at(xs, 1n)), 0n, slice(xs, 3n, Nat.sub(fidx(xs, 16n), 1n)), drop(xs, fidx(xs, 16n)), Nil{})
    case 9n:
      fm0(9n, "", nv(at(xs, 1n)), Nil{}, Nil{}, Nil{})
    case 10n:
      Fm{10n, "", 0n, tok(at(xs, lo)), take(xs, lo), drop(xs, 1n+lo), Nil{}}
    case 11n:
      fm0(11n, "", Bool.pick(Nat, eq(ca(xs, Nat.sub(n, 2n)), 33n), 1n, 0n), fm.init(xs, n), gi(at(xs, Nat.sub(n, 1n))), Nil{})
    case 12n:
      fm0(12n, nm(at(xs, 0n)), 0n, gi(at(xs, 1n)), Nil{}, Nil{})
    case 13n:
      fm0(13n, nm(at(xs, 0n)), 0n, gi(at(xs, 1n)), Nil{}, Nil{})
    case 14n:
      fm0(13n, nm(at(xs, 1n)), 1n, gi(at(xs, 2n)), Nil{}, Nil{})
    case 15n:
      fm0(13n, nm(at(xs, 1n)), 1n, Nil{}, Nil{}, Nil{})
    case 16n:
      fm.one(ca(xs, 0n), at(xs, 0n))
    case j:
      fm.err("not an expression")

def pk(c: Bool, a: Nat, b: Nat) -> Nat:
  Bool.pick(Nat, c, a, b)

def and3(a: Bool, b: Bool, c: Bool) -> Bool:
  Bool.and(a, Bool.and(b, c))

# The form of an expression's items.
def fm(+xs: List<&2, TT>) -> Fm:
  +n = len(xs)
  +c0 = ca(xs, 0n)
  +c1 = ca(xs, 1n)
  +c2 = ca(xs, 2n)
  +c3 = ca(xs, 3n)
  +lo = low(xs)
  +arr = Nat.is_gt(fidx(xs, 16n), 0n)
  fm.mk(pk(eq(n, 0n), 0n,
    pk(Bool.and(eq(c0, 1n), eq(c1, 14n)), 1n,
    pk(and3(eq(c0, 19n), eq(c1, 1n), eq(c2, 14n)), 2n,
    pk(and3(eq(c0, 20n), eq(c1, 1n), eq(c2, 14n)), 3n,
    pk(eq(c0, 4n), 4n,
    pk(Bool.and(and3(eq(c0, 17n), eq(c1, 1n), eq(c2, 15n)), arr), 5n,
    pk(Bool.and(and3(eq(c0, 17n), eq(c1, 20n), eq(c2, 1n)), Bool.and(eq(c3, 15n), arr)), 6n,
    pk(Bool.and(and3(eq(c0, 17n), eq(c1, 19n), eq(c2, 1n)), Bool.and(eq(c3, 15n), arr)), 7n,
    pk(Bool.and(and3(eq(c0, 18n), eq(c1, 1n), eq(c2, 15n)), arr), 8n,
    pk(and3(eq(c0, 18n), eq(c1, 2n), eq(n, 2n)), 9n,
    pk(Nat.is_gt(lb.l(lo), 0n), 10n,
    pk(Bool.and(Nat.is_ge(n, 2n), eq(ca(xs, Nat.sub(n, 1n)), 9n)), 11n,
    pk(and3(eq(n, 2n), eq(c0, 1n), eq(c1, 11n)), 12n,
    pk(and3(eq(n, 2n), eq(c0, 1n), eq(c1, 12n)), 13n,
    pk(Bool.and(and3(eq(n, 3n), eq(c0, 19n), eq(c1, 1n)), eq(c2, 12n)), 14n,
    pk(and3(eq(n, 2n), eq(c0, 19n), eq(c1, 1n)), 15n,
    pk(eq(n, 1n), 16n, 99n))))))))))))))))), xs, n, lb.i(lo))

# Patterns
# --------

type PS2 is Data:
  PS2{+cur: List<&2, TT>, +acc: List<&2, List<&2, TT>>, +glue: Bool}

def ps.put(att: Bool, x: TT, cur: List<&2, TT>, acc: List<&2, List<&2, TT>>, glue: Bool) -> PS2:
  match att:
    case True{}:
      PS2{Con{x, cur}, acc, glue}
    case False{}:
      PS2{[x], Con{List.reverse(&2, TT, cur), acc}, glue}

def ps.step(+c: Nat, x: TT, st: PS2) -> PS2:
  match st:
    case PS2{+cur, acc, glue}:
      ps.put(Bool.or(glue, Bool.or(eq(len(cur), 0n), Bool.or(eq(c, 28n), Bool.and(eq(c, 11n), eq(ca(cur, 0n), 1n))))),
        x, cur, acc, Bool.or(eq(c, 19n), Bool.or(eq(c, 4n), eq(c, 28n))))

def ps.go(xs: List<&2, TT>, st: PS2) -> PS2:
  match xs:
    case Nil{}:
      st
    case Con{+h, t}:
      ps.go(t, ps.step(code(h), h, st))

def ps.fin(st: PS2) -> List<&2, List<&2, TT>>:
  match st:
    case PS2{cur, acc, glue}:
      sp.fin(cur, acc)

# the patterns of a case, one run of items each
def psplit(xs: List<&2, TT>) -> List<&2, List<&2, TT>>:
  ps.fin(ps.go(xs, PS2{Nil{}, Nil{}, False{}}))

def pf.one(c0: Nat, +x: TT) -> Fm:
  match c0:
    case 1n:
      fm0(1n, nm(x), 0n, Nil{}, Nil{}, Nil{})
    case 2n:
      fm0(3n, "", nv(x), Nil{}, Nil{}, Nil{})
    case 3n:
      fm0(4n, "", nv(x), Nil{}, Nil{}, Nil{})
    case 5n:
      fm0(5n, "", nv(x), Nil{}, Nil{}, Nil{})
    case 6n:
      fm0(6n, nm(x), 0n, Nil{}, Nil{}, Nil{})
    case 9n:
      fm0(9n, "", 0n, gi(x), Nil{}, Nil{})
    case 10n:
      fm0(10n, "", 0n, gi(x), Nil{}, Nil{})
    case j:
      fm.err("not a pattern")

def pf.mk(f: Nat, +xs: List<&2, TT>, +ci: Nat) -> Fm:
  match f:
    case 1n:
      fm0(8n, "", 0n, take(xs, Nat.sub(ci, 1n)), drop(xs, ci), Nil{})
    case 2n:
      fm0(7n, "", nv(at(xs, 0n)), drop(xs, 1n), Nil{}, Nil{})
    case 3n:
      pf.one(ca(xs, 0n), at(xs, 0n))
    case 4n:
      fm0(1n, nm(at(xs, 1n)), 1n, Nil{}, Nil{}, Nil{})
    case 5n:
      fm0(2n, nm(at(xs, 0n)), 0n, gi(at(xs, 1n)), Nil{}, Nil{})
    case j:
      fm.err("not a pattern")

# The form of a pattern's items.
def pf(+xs: List<&2, TT>) -> Fm:
  +n = len(xs)
  +c0 = ca(xs, 0n)
  +c1 = ca(xs, 1n)
  +ci = fidx(xs, 28n)
  pf.mk(pk(Nat.is_gt(ci, 0n), 1n, pk(eq(c0, 4n), 2n, pk(eq(n, 1n), 3n,
    pk(and3(eq(n, 2n), eq(c0, 19n), eq(c1, 1n)), 4n, pk(and3(eq(n, 2n), eq(c0, 1n), eq(c1, 11n)), 5n, 0n))))), xs, ci)

type QO is Data:
  QOne{+f: Fm}
  QMany{+xss: List<&2, List<&2, TT>>}

type QR is Data:
  Q1R{+p: A.Pat}
  QNR{+ps: List<&2, A.Pat>}

def q.one(r: QR) -> A.Pat:
  match r:
    case Q1R{p}:
      p
    case QNR{ps}:
      A.PErr{}

def q.many(r: QR) -> List<&2, A.Pat>:
  match r:
    case Q1R{p}:
      Nil{}
    case QNR{ps}:
      ps

def ptup(ps: List<&2, A.Pat>) -> A.Pat:
  match ps:
    case Nil{}:
      A.PErr{}
    case Con{p, Nil{}}:
      p
    case Con{p, Con{q, r}}:
      A.PCtr{"Tuple", [p, ptup(Con{q, r})]}

def plst(ps: List<&2, A.Pat>) -> A.Pat:
  match ps:
    case Nil{}:
      A.PCtr{"Nil", Nil{}}
    case Con{p, r}:
      A.PCtr{"Con", [p, plst(r)]}

def pt(+fuel: Nat, op: QO) -> QR:
  match fuel op:
    case 0n o:
      Q1R{A.PErr{}}
    case 1n+f QOne{Fm{k, s, n, t, a, b, c}}:
      match k:
        case 1n:
          Q1R{A.PVar{eq(n, 1n), s}}
        case 2n:
          Q1R{A.PCtr{s, q.many(pt(f, QMany{commas(a)}))}}
        case 3n:
          Q1R{A.PNum{n}}
        case 4n:
          Q1R{A.PNat{n, A.PCtr{"Zero", Nil{}}}}
        case 5n:
          Q1R{A.PChr{n}}
        case 6n:
          Q1R{A.PStr{s}}
        case 7n:
          Q1R{A.PNat{n, q.one(pt(f, QOne{pf(a)}))}}
        case 8n:
          Q1R{A.PCtr{"Con", [q.one(pt(f, QOne{pf(a)})), q.one(pt(f, QOne{pf(b)}))]}}
        case 9n:
          Q1R{ptup(q.many(pt(f, QMany{commas(a)})))}
        case 10n:
          Q1R{plst(q.many(pt(f, QMany{commas(a)})))}
        case j:
          Q1R{A.PErr{}}
    case 1n+f QMany{Nil{}}:
      QNR{Nil{}}
    case 1n+f QMany{Con{h, t}}:
      QNR{Con{q.one(pt(f, QOne{pf(h)})), q.many(pt(f, QMany{t}))}}

def pat(f: Nat, xs: List<&2, TT>) -> A.Pat:
  q.one(pt(f, QOne{pf(xs)}))

def pats(f: Nat, xs: List<&2, TT>) -> List<&2, A.Pat>:
  q.many(pt(f, QMany{psplit(xs)}))

# Expressions' pieces
# -------------------

def tup(es: List<&2, A.Ex>) -> A.Ex:
  match es:
    case Nil{}:
      A.EErr{"an empty tuple"}
    case Con{e, Nil{}}:
      e
    case Con{e, Con{d, r}}:
      A.ECtr{"Tuple", [e, tup(Con{d, r})]}

def lst(es: List<&2, A.Ex>) -> A.Ex:
  match es:
    case Nil{}:
      A.ECtr{"Nil", Nil{}}
    case Con{e, r}:
      A.ECtr{"Con", [e, lst(r)]}

def opn(k: Nat) -> String:
  match k:
    case 1n:
      "add"
    case 2n:
      "sub"
    case 3n:
      "mul"
    case 4n:
      "div"
    case 5n:
      "mod"
    case 6n:
      "is_lt"
    case 7n:
      "is_le"
    case 8n:
      "is_gt"
    case 9n:
      "is_ge"
    case 13n:
      "and"
    case 14n:
      "or"
    case 15n:
      "xor"
    case 16n:
      "shln"
    case j:
      "shrn"

def call2(f: String, l: A.Ex, r: A.Ex) -> A.Ex:
  A.EApp{A.EVar{f}, [l, r]}

def bin.ty(none: Bool, k: Nat, ty: String, l: A.Ex, r: A.Ex) -> A.Ex:
  match none:
    case True{}:
      A.EErr{"an operator needs (.. : T)"}
    case False{}:
      call2(ty ++ "." ++ opn(k), l, r)

def bin.op(k: Nat, +ty: String, l: A.Ex, r: A.Ex) -> A.Ex:
  match k:
    case 10n:
      call2("Bool.and", l, r)
    case 11n:
      call2("Bool.or", l, r)
    case 12n:
      call2("String.append", l, r)
    case j:
      bin.ty(String.is_empty(ty), j, ty, l, r)

# the meaning of l t r, inside (.. : ty)
def bin(t: L.Tok, ty: String, l: A.Ex, r: A.Ex) -> A.Ex:
  match t:
    case L.TArr{}:
      A.EAll{1n, "", l, r}
    case L.TBarOp{}:
      A.ETyp{"Either", False{}, [l, r]}
    case L.TAmpOp{}:
      A.ESig{"", l, r}
    case L.TCons{}:
      A.ECtr{"Con", [l, r]}
    case L.TMeet{}:
      A.EMin{l, r}
    case L.TOp{k}:
      bin.op(k, ty, l, r)
    case o:
      A.EErr{"not an operator"}

# the type an operand is read at
def ity(t: L.Tok, ty: String) -> String:
  match t:
    case L.TOp{k}:
      ty
    case o:
      ""

def es.init(es: List<&2, A.Ex>) -> List<&2, A.Ex>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, Nil{}}:
      Nil{}
    case Con{e, Con{d, r}}:
      Con{e, es.init(Con{d, r})}

def es.last(es: List<&2, A.Ex>) -> A.Ex:
  match es:
    case Nil{}:
      A.EErr{"a do block with no type"}
    case Con{e, Nil{}}:
      e
    case Con{e, Con{d, r}}:
      es.last(Con{d, r})

def bindx(m: String, +es: List<&2, A.Ex>, ta: A.Ex, v: A.Ex, lam: A.Ex) -> A.Ex:
  A.EApp{A.EVar{m ++ ".bind"}, List.append(&2, A.Ex, es.init(es), [ta, es.last(es), v, lam])}

def purex(m: String, es: List<&2, A.Ex>, e: A.Ex) -> A.Ex:
  A.EApp{A.EVar{m ++ ".pure"}, List.append(&2, A.Ex, es, [e])}

# f!(x), a call for the GPU, is the call under an erased let of the
# label 3n: `-! = &3; f(x)`. The mark is dead, so the call means what it
# meant; the compiler reads it.
def bang(n: Nat, e: A.Ex) -> A.Ex:
  match n:
    case 0n:
      e
    case m:
      A.ELet{0n, "!", A.EQua{3n}, e}

# Statements
# ----------

type Sm is Data:
  Sm{+k: Nat, +s: String, +n: Nat, +ns: List<&2, String>, +a: List<&2, TT>, +b: List<&2, TT>}

def names(xs: List<&2, TT>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{nm(h), names(t)}

def all.names(xs: List<&2, TT>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(eq(code(h), 1n), all.names(t))

# %e : P, or %E@e : P (E names e in P)
def sm.rwt(+xs: List<&2, TT>) -> Sm:
  +j = fidx(xs, 15n)
  +l = slice(xs, 1n, Nat.sub(j, 1n))
  +k = fidx(l, 17n)
  Bool.pick(Sm, Nat.is_gt(k, 0n), Sm{3n, nm(at(l, 0n)), 0n, Nil{}, drop(l, k), drop(xs, j)},
    Sm{3n, "", 0n, Nil{}, l, drop(xs, j)})

def sm.mk(f: Nat, +xs: List<&2, TT>, +n: Nat, +e: Nat) -> Sm:
  match f:
    case 1n:
      Sm{1n, "", 0n, names(slice(xs, 1n, Nat.sub(n, 1n))), Nil{}, Nil{}}
    case 2n:
      Sm{2n, nm(at(xs, 1n)), 0n, Nil{}, gi(at(xs, 2n)), Nil{}}
    case 3n:
      sm.rwt(xs)
    case 4n:
      Sm{4n, nm(at(xs, 0n)), 1n, Nil{}, drop(xs, e), Nil{}}
    case 5n:
      Sm{4n, nm(at(xs, 1n)), 2n, Nil{}, drop(xs, e), Nil{}}
    case 6n:
      Sm{4n, nm(at(xs, 1n)), 0n, Nil{}, drop(xs, e), Nil{}}
    case 7n:
      Sm{6n, "", 0n, names(take(xs, Nat.sub(e, 1n))), drop(xs, e), Nil{}}
    case 8n:
      Sm{5n, nm(at(xs, e)), 0n, Nil{}, take(xs, Nat.sub(e, 1n)), Nil{}}
    case j:
      Sm{7n, "", 0n, Nil{}, xs, Nil{}}

# The form of a statement's items: 1 a match, 2 a do, 3 a rewrite, 4 a
# let, 5 a destructuring let, 6 a parallel let, 7 an expression.
def sm(+xs: List<&2, TT>) -> Sm:
  +n = len(xs)
  +c0 = ca(xs, 0n)
  +c1 = ca(xs, 1n)
  +n0 = nm(at(xs, 0n))
  +e = fidx(xs, 24n)
  +nl = Nat.sub(e, 1n)
  +let = Nat.is_gt(e, 0n)
  sm.mk(pk(Bool.and(eq(c0, 1n), String.eq(n0, "match")), 1n,
    pk(and3(eq(c0, 1n), String.eq(n0, "do"), Bool.and(eq(c1, 1n), eq(ca(xs, 2n), 12n))), 2n,
    pk(eq(c0, 32n), 3n,
    pk(and3(let, eq(nl, 1n), eq(c0, 1n)), 4n,
    pk(Bool.and(and3(let, eq(nl, 2n), eq(c0, 19n)), eq(c1, 1n)), 5n,
    pk(Bool.and(and3(let, eq(nl, 2n), eq(c0, 20n)), eq(c1, 1n)), 6n,
    pk(and3(let, Nat.is_ge(nl, 2n), all.names(take(xs, nl))), 7n,
    pk(let, 8n, 9n)))))))), xs, n, e)

def dm.mk(f: Nat, +xs: List<&2, TT>, +bk: Nat, +e: Nat) -> Sm:
  match f:
    case 1n:
      Sm{1n, "", 0n, Nil{}, drop(xs, 1n), Nil{}}
    case 2n:
      Sm{2n, nm(at(xs, 0n)), 0n, Nil{}, slice(xs, 2n, Nat.sub(bk, 1n)), drop(xs, bk)}
    case 3n:
      Sm{3n, "", 0n, Nil{}, Nil{}, drop(xs, bk)}
    case 4n:
      Sm{4n, nm(at(xs, 0n)), 0n, Nil{}, slice(xs, 2n, Nat.sub(e, 1n)), drop(xs, e)}
    case 5n:
      Sm{5n, "", 0n, Nil{}, xs, Nil{}}
    case 6n:
      Sm{3n, "", 0n, Nil{}, Nil{}, xs}
    case j:
      Sm{7n, "", 0n, Nil{}, Nil{}, Nil{}}

# The form of a do block's statement: 1 return, 2 a bind, 3 a step, 4 a
# let, 5 the last expression, 7 a match or a do.
def dm(+xs: List<&2, TT>, last: Bool) -> Sm:
  +c0 = ca(xs, 0n)
  +c1 = ca(xs, 1n)
  +n0 = nm(at(xs, 0n))
  +bk = fidx(xs, 27n)
  +e = fidx(xs, 24n)
  dm.mk(pk(Bool.and(eq(c0, 1n), String.eq(n0, "return")), 1n,
    pk(Bool.and(eq(c0, 1n), Bool.or(String.eq(n0, "match"), String.eq(n0, "do"))), 7n,
    pk(Bool.and(Nat.is_gt(bk, 0n), eq(c1, 15n)), 2n,
    pk(Nat.is_gt(bk, 0n), 3n,
    pk(Bool.and(Nat.is_gt(e, 0n), eq(c1, 15n)), 4n,
    pk(last, 5n, 6n)))))), xs, bk, e)

def ls.none(ls: List<&2, Ln>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{h, t}:
      False{}

# The parser
# ----------

type PO is Data:
  PF{+ty: String, +f: Fm}
  PA{+xss: List<&2, List<&2, TT>>}
  PB{+ls: List<&2, Ln>}
  PS{+s: Sm, +xs: List<&2, TT>, +blk: List<&2, TT>, +rest: List<&2, Ln>}
  PC{+ls: List<&2, Ln>}
  PD{+m: String, +es: List<&2, A.Ex>, +ls: List<&2, Ln>}
  PT{+s: Sm, +m: String, +es: List<&2, A.Ex>, +xs: List<&2, TT>, +blk: List<&2, TT>, +rest: List<&2, Ln>}

type PR is Data:
  RE{+e: A.Ex}
  RL{+es: List<&2, A.Ex>}
  RC{+cs: List<&2, A.Case>}

def r.e(r: PR) -> A.Ex:
  match r:
    case RE{e}:
      e
    case o:
      A.EErr{"not an expression"}

def r.l(r: PR) -> List<&2, A.Ex>:
  match r:
    case RL{es}:
      es
    case o:
      Nil{}

def r.c(r: PR) -> List<&2, A.Case>:
  match r:
    case RC{cs}:
      cs
    case o:
      Nil{}

def pe(ty: String, xs: List<&2, TT>) -> PO:
  PF{ty, fm(xs)}

def mid(+xs: List<&2, TT>) -> List<&2, TT>:
  slice(xs, 1n, Nat.sub(len(xs), 1n))

def px(+fuel: Nat, op: PO) -> PR:
  match fuel op:
    case 0n o:
      RE{A.EErr{"nested too deep"}}
    case 1n+f PF{ty, Fm{k, s, n, t, a, b, c}}:
      match k:
        case 0n:
          RE{A.EErr{s}}
        case 1n:
          RE{A.ELam{n, s, r.e(px(f, pe("", a)))}}
        case 4n:
          RE{A.ENat{n, r.e(px(f, pe("", a)))}}
        case 5n:
          RE{A.EAll{n, s, r.e(px(f, pe("", a))), r.e(px(f, pe("", b)))}}
        case 8n:
          RE{A.ESig{s, r.e(px(f, pe("", a))), r.e(px(f, pe("", b)))}}
        case 9n:
          RE{A.EQua{n}}
        case 10n:
          RE{bin(t, ty, r.e(px(f, pe(ity(t, ty), a))), r.e(px(f, pe(ity(t, ty), b))))}
        case 11n:
          RE{bang(n, A.EApp{r.e(px(f, pe("", a))), r.l(px(f, PA{commas(b)}))})}
        case 12n:
          RE{A.ECtr{s, r.l(px(f, PA{commas(a)}))}}
        case 13n:
          RE{A.ETyp{s, eq(n, 1n), r.l(px(f, PA{commas(a)}))}}
        case 15n:
          RE{A.EVar{s}}
        case 31n:
          RE{flt.ex(s)}
        case 16n:
          RE{A.ENum{n}}
        case 17n:
          RE{A.ENat{n, A.ENil{}}}
        case 18n:
          RE{A.EChr{n}}
        case 19n:
          RE{A.EStr{s}}
        case 20n:
          RE{A.EHol{s}}
        case 21n:
          RE{A.ERfl{}}
        case 22n:
          px(f, PB{lines(a)})
        case 23n:
          RE{tup(r.l(px(f, PA{commas(a)})))}
        case 24n:
          px(f, pe(s, a))
        case 30n:
          RE{A.EAnn{r.e(px(f, pe(s, a))), A.EVar{s}}}
        case 25n:
          px(f, pe(ty, a))
        case 26n:
          RE{lst(r.l(px(f, PA{commas(a)})))}
        case 27n:
          RE{A.EEql{r.e(px(f, pe("", a))), r.e(px(f, pe("", b))), r.e(px(f, pe("", c)))}}
        case 28n:
          RE{A.EAll{1n, "_", A.EEql{r.e(px(f, pe("", a))), r.e(px(f, pe("", b))), r.e(px(f, pe("", c)))}, A.EVar{"Empty"}}}
        case 29n:
          RE{A.EAnn{r.e(px(f, pe("", a))), r.e(px(f, pe("", c)))}}
        case j:
          RE{A.EErr{"not an expression"}}
    case 1n+f PA{Nil{}}:
      RL{Nil{}}
    case 1n+f PA{Con{h, t}}:
      RL{Con{r.e(px(f, pe("", h))), r.l(px(f, PA{t}))}}
    case 1n+f PB{Nil{}}:
      RE{A.EErr{"a block is empty"}}
    case 1n+f PB{Con{Ln{xs, blk}, rest}}:
      px(f, PS{sm(xs), xs, blk, rest})
    case 1n+f PS{Sm{k, s, n, ns, a, b}, xs, blk, rest}:
      match k:
        case 1n:
          RE{A.EMat{ns, r.c(px(f, PC{lines(blk)}))}}
        case 2n:
          px(f, PD{s, r.l(px(f, PA{commas(a)})), lines(blk)})
        case 3n:
          RE{A.ERwt{r.e(px(f, pe("", a))), s, r.e(px(f, pe("", b))), r.e(px(f, PB{rest}))}}
        case 4n:
          RE{A.ELet{n, s, r.e(px(f, pe("", a))), r.e(px(f, PB{rest}))}}
        case 5n:
          RE{A.EDes{pat(f, a), s, r.e(px(f, PB{rest}))}}
        case 6n:
          RE{A.EPar{ns, r.l(px(f, PA{calls(a)})), r.e(px(f, PB{rest}))}}
        case j:
          match rest:
            case Nil{}:
              px(f, pe("", xs))
            case Con{h, t}:
              RE{A.EErr{"a statement after an expression"}}
    case 1n+f PC{Nil{}}:
      RC{Nil{}}
    case 1n+f PC{Con{Ln{xs, blk}, rest}}:
      RC{Con{A.Case{pats(f, mid(xs)), r.e(px(f, PB{lines(blk)}))}, r.c(px(f, PC{rest}))}}
    case 1n+f PD{m, es, Nil{}}:
      RE{A.EErr{"a do block is empty"}}
    case 1n+f PD{m, es, Con{Ln{xs, blk}, rest}}:
      px(f, PT{dm(xs, ls.none(rest)), m, es, xs, blk, rest})
    case 1n+f PT{Sm{k, s, n, ns, a, b}, m, es, xs, blk, rest}:
      match k:
        case 1n:
          RE{purex(m, es, r.e(px(f, pe("", a))))}
        case 2n:
          RE{bindx(m, es, r.e(px(f, pe("", a))), r.e(px(f, pe("", b))), A.ELam{1n, s, r.e(px(f, PD{m, es, rest}))})}
        case 3n:
          RE{bindx(m, es, A.EVar{"Unit"}, r.e(px(f, pe("", b))), A.ELam{1n, "_", r.e(px(f, PD{m, es, rest}))})}
        case 4n:
          RE{A.ELet{1n, s, A.EAnn{r.e(px(f, pe("", b))), r.e(px(f, pe("", a)))}, r.e(px(f, PD{m, es, rest}))}}
        case 5n:
          px(f, pe("", xs))
        case j:
          px(f, PB{[Ln{xs, blk}]})

# Declarations
# ------------

def ex(f: Nat, xs: List<&2, TT>) -> A.Ex:
  r.e(px(f, pe("", xs)))

def par.mk(k: Nat, +f: Nat, +xs: List<&2, TT>) -> A.Par:
  match k:
    case 1n:
      A.Par{3n, nm(at(xs, 0n)), A.ENil{}}
    case 2n:
      A.Par{1n, nm(at(xs, 0n)), ex(f, drop(xs, 2n))}
    case 3n:
      A.Par{2n, nm(at(xs, 1n)), ex(f, drop(xs, 3n))}
    case 4n:
      A.Par{0n, nm(at(xs, 1n)), ex(f, drop(xs, 3n))}
    case j:
      A.Par{1n, "?", A.EErr{"not a parameter"}}

# a parameter or a field: x, x: T, +x: T or -x: T
def par(f: Nat, +xs: List<&2, TT>) -> A.Par:
  +c0 = ca(xs, 0n)
  +c1 = ca(xs, 1n)
  +c2 = ca(xs, 2n)
  par.mk(pk(Bool.and(eq(len(xs), 1n), eq(c0, 1n)), 1n, pk(Bool.and(eq(c0, 1n), eq(c1, 15n)), 2n,
    pk(and3(eq(c0, 19n), eq(c1, 1n), eq(c2, 15n)), 3n, pk(and3(eq(c0, 20n), eq(c1, 1n), eq(c2, 15n)), 4n, 0n)))), f, xs)

def pars(+f: Nat, xss: List<&2, List<&2, TT>>) -> List<&2, A.Par>:
  match xss:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{par(f, h), pars(f, t)}

def ctors(+f: Nat, ls: List<&2, Ln>) -> List<&2, A.Ctr>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{Ln{+xs, blk}, t}:
      Con{A.Ctr{nm(at(xs, 0n)), pars(f, commas(gi(at(xs, 1n))))}, ctors(f, t)}

def law.frm(k: Nat, +f: Nat, +xs: List<&2, TT>, +w: Nat, r: A.Ex) -> A.Ex:
  match k:
    case 1n:
      A.EAll{1n, nm(at(xs, 1n)), ex(f, drop(xs, 3n)), r}
    case 2n:
      A.EAll{2n, nm(at(xs, 2n)), ex(f, drop(xs, 4n)), r}
    case 3n:
      A.EAll{0n, nm(at(xs, 2n)), ex(f, drop(xs, 4n)), r}
    case 4n:
      A.EAll{1n, nm(at(xs, 1n)), A.ESig{nm(at(xs, 1n)), ex(f, slice(xs, 3n, Nat.sub(w, 1n))), ex(f, drop(xs, w))}, r}
    case 5n:
      A.ESig{nm(at(xs, 1n)), ex(f, drop(xs, 3n)), r}
    case j:
      ex(f, xs)

# one line of a law, r what its later lines say
def law.ln(f: Nat, +xs: List<&2, TT>, r: A.Ex) -> A.Ex:
  +n0 = nm(at(xs, 0n))
  +c1 = ca(xs, 1n)
  +isf = Bool.and(eq(ca(xs, 0n), 1n), String.eq(n0, "for"))
  +w = nidx(xs, "where")
  law.frm(pk(and3(isf, eq(c1, 1n), Nat.is_gt(w, 0n)), 4n, pk(Bool.and(isf, eq(c1, 1n)), 1n, pk(Bool.and(isf, eq(c1, 19n)), 2n,
    pk(Bool.and(isf, eq(c1, 20n)), 3n, pk(Bool.and(eq(ca(xs, 0n), 1n), Bool.and(String.eq(n0, "exs"), eq(ca(xs, 2n), 15n))), 5n, 0n))))), f, xs, w, r)

def law.ty(+f: Nat, ls: List<&2, Ln>) -> A.Ex:
  match ls:
    case Nil{}:
      A.ENil{}
    case Con{Ln{xs, blk}, t}:
      law.ln(f, xs, law.ty(f, t))

# a def's name, less the '?' that marks it unsafe
def def.name(+s: String) -> String:
  +n = String.length(s)
  Bool.pick(String, U32.is_eq(L.hd(String.drop(s, Nat.sub(n, 1n))), 63), String.take(s, Nat.sub(n, 1n)), s)

def def.q(+s: String) -> Bool:
  U32.is_eq(L.hd(String.drop(s, Nat.sub(String.length(s), 1n))), 63)

# An import, as upstream reads its line (bend2/bend.ts, book_load). With
# no name after it, it is Base (or F64, bendbis's own: lib/F64.bend).
# With one, its path ends in .bend and, before that and after one "./"
# at its head, is "/" or any number of "../" and then plain names with
# a "/" between them: a name starts with a letter or _ and goes on with
# letters, digits, _ and -. So no name has a dot, a path has no ".."
# past its head, and no name starts with a digit. (Upstream also
# refuses a path that a link resolves to names that are not plain: the
# file's real path is not read here.)

# what a character is in a path: 1n '/', 2n a letter or _, 3n a digit or -, 0n another (the end too)
def imp.cls(+x: U32) -> Nat:
  pk(U32.is_eq(x, 47), 1n, pk(L.is.alpha(x), 2n, pk(Bool.or(L.is.digit(x), U32.is_eq(x, 45)), 3n, 0n)))

# s is plain names with a '/' between them. st: 0n a name starts here,
# 1n one is being read; c: what s's head is
def imp.plain(s: String, st: Nat, c: Nat) -> Bool:
  match s st c:
    case SNil{} 1n+p k:
      True{}
    case SCon{h, +t} 0n 2n:
      imp.plain(t, 1n, imp.cls(L.hd(t)))
    case SCon{h, +t} 1n+p 1n:
      imp.plain(t, 0n, imp.cls(L.hd(t)))
    case SCon{h, +t} 1n+p 2n:
      imp.plain(t, 1n, imp.cls(L.hd(t)))
    case SCon{h, +t} 1n+p 3n:
      imp.plain(t, 1n, imp.cls(L.hd(t)))
    case r a b:
      False{}

def imp.names(+s: String) -> Bool:
  imp.plain(s, 0n, imp.cls(L.hd(s)))

# any number of "../", then names (n: no more of them than s is long)
def imp.ups(n: Nat, +s: String) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      Bool.pick(Bool, String.starts_with(s, "../"), imp.ups(p, String.drop(s, 3n)), imp.names(s))

def imp.body(+s: String) -> Bool:
  Bool.pick(Bool, String.starts_with(s, "/"), imp.names(String.drop(s, 1n)), imp.ups(String.length(s), s))

def imp.head(+s: String) -> Bool:
  imp.body(Bool.pick(String, String.starts_with(s, "./"), String.drop(s, 2n), s))

def imp.ok(+p: String) -> Bool:
  +n = Nat.sub(String.length(p), 5n)
  Bool.and(String.eq(String.drop(p, n), ".bend"), imp.head(String.take(p, n)))

def imp.dec(ok: Bool, p: String, as: String) -> A.Decl:
  match ok:
    case True{}:
      A.DImp{p, as}
    case False{}:
      A.DErr{"not an import upstream reads: 'import Base', or 'import <path>.bend as <Name>', the path of plain names (each starts with a letter or _, then letters, digits, _ and -)"}

def imp.mk(+p: String, +as: String) -> A.Decl:
  imp.dec(Bool.pick(Bool, String.is_empty(as), Bool.or(String.eq(p, "Base"), String.eq(p, "F64")), imp.ok(p)), p, as)

def decl.mk(k: Nat, +f: Nat, uns: Bool, +xs: List<&2, TT>, +blk: List<&2, TT>, +n: Nat) -> A.Decl:
  match k:
    case 1n:
      imp.mk(nm(at(xs, 0n)), Bool.pick(String, eq(n, 3n), nm(at(xs, 2n)), ""))
    case 2n:
      A.DTyp{nm(at(xs, 1n)), pars(f, commas(gi(at(xs, 2n)))), ex(f, slice(xs, 4n, Nat.sub(n, 1n))), ctors(f, lines(blk))}
    case 3n:
      A.DTyp{nm(at(xs, 1n)), Nil{}, ex(f, slice(xs, 3n, Nat.sub(n, 1n))), ctors(f, lines(blk))}
    case 4n:
      A.DDef{def.name(nm(at(xs, 1n))), Bool.or(uns, def.q(nm(at(xs, 1n)))), pars(f, commas(gi(at(xs, 2n)))), ex(f, slice(xs, 4n, Nat.sub(n, 1n))), r.e(px(f, PB{lines(blk)}))}
    case 5n:
      A.DDef{def.name(nm(at(xs, 1n))), Bool.or(uns, def.q(nm(at(xs, 1n)))), pars(f, commas(gi(at(xs, 2n)))), A.ENil{}, r.e(px(f, PB{lines(blk)}))}
    case 6n:
      A.DLaw{nm(at(xs, 1n)), law.ty(f, lines(blk))}
    case 7n:
      A.DImp{"", "@"}
    case j:
      A.DErr{"not a declaration"}

def is.uns(+xs: List<&2, TT>) -> Bool:
  and3(eq(ca(xs, 0n), 17n), eq(ca(xs, 1n), 1n), String.eq(nm(at(xs, 1n)), "unsafe"))

# One declaration: an import, a type, a def or a law. uns: @unsafe
# stands on the line above.
def decl(f: Nat, uns: Bool, +ys: List<&2, TT>, blk: List<&2, TT>) -> A.Decl:
  +u = is.uns(ys)
  +xs = Bool.pick(List<&2, TT>, u, drop(ys, 2n), ys)
  +n = len(xs)
  +c0 = ca(xs, 0n)
  +n0 = nm(at(xs, 0n))
  +nmd = Bool.and(eq(c0, 1n), eq(ca(xs, 1n), 1n))
  decl.mk(pk(eq(c0, 35n), 1n,
    pk(and3(nmd, String.eq(n0, "type"), eq(ca(xs, 2n), 12n)), 2n,
    pk(Bool.and(nmd, String.eq(n0, "type")), 3n,
    pk(and3(nmd, String.eq(n0, "def"), Bool.and(eq(ca(xs, 2n), 9n), eq(ca(xs, 3n), 16n))), 4n,
    pk(and3(nmd, String.eq(n0, "def"), eq(ca(xs, 2n), 9n)), 5n,
    pk(Bool.and(nmd, String.eq(n0, "law")), 6n,
    pk(Bool.and(u, eq(n, 0n)), 7n, 0n))))))), f, Bool.or(uns, u), xs, blk, n)

def lone.uns(+xs: List<&2, TT>) -> Bool:
  Bool.and(is.uns(xs), eq(len(xs), 2n))

def decls(ls: List<&2, Ln>, +f: Nat, uns: Bool) -> List<&2, A.Decl>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{Ln{+xs, blk}, t}:
      Con{decl(f, uns, xs, blk), decls(t, f, lone.uns(xs))}

# The declarations a text spells.
def parse(s: String) -> List<&2, A.Decl>:
  +ts = L.tokens(s)
  decls(lines(tree(ts)), Nat.add(200n, List.length(&2, L.Tok, ts)), False{})

# Errors
# ------

type ON is Data:
  OE{+e: A.Ex}
  OEs{+es: List<&2, A.Ex>}
  OP{+p: A.Pat}
  OPs{+ps: List<&2, A.Pat>}
  OCs{+cs: List<&2, A.Case>}

# no EErr and no PErr inside
def ok.go(+f: Nat, n: ON) -> Bool:
  match f n:
    case 0n o:
      False{}
    case 1n+g OE{A.EErr{m}}:
      False{}
    case 1n+g OE{A.ENat{n, e}}:
      ok.go(g, OE{e})
    case 1n+g OE{A.ECtr{n, xs}}:
      ok.go(g, OEs{xs})
    case 1n+g OE{A.ELam{q, x, b}}:
      ok.go(g, OE{b})
    case 1n+g OE{A.EApp{a, xs}}:
      Bool.and(ok.go(g, OE{a}), ok.go(g, OEs{xs}))
    case 1n+g OE{A.ETyp{n, plus, xs}}:
      ok.go(g, OEs{xs})
    case 1n+g OE{A.EAnn{x, t}}:
      Bool.and(ok.go(g, OE{x}), ok.go(g, OE{t}))
    case 1n+g OE{A.EEql{a, b, t}}:
      Bool.and(ok.go(g, OE{a}), Bool.and(ok.go(g, OE{b}), ok.go(g, OE{t})))
    case 1n+g OE{A.ERwt{e, nm, p, b}}:
      Bool.and(ok.go(g, OE{e}), Bool.and(ok.go(g, OE{p}), ok.go(g, OE{b})))
    case 1n+g OE{A.EAll{q, x, a, b}}:
      Bool.and(ok.go(g, OE{a}), ok.go(g, OE{b}))
    case 1n+g OE{A.ESig{x, a, b}}:
      Bool.and(ok.go(g, OE{a}), ok.go(g, OE{b}))
    case 1n+g OE{A.EMin{a, b}}:
      Bool.and(ok.go(g, OE{a}), ok.go(g, OE{b}))
    case 1n+g OE{A.ELet{q, x, v, b}}:
      Bool.and(ok.go(g, OE{v}), ok.go(g, OE{b}))
    case 1n+g OE{A.EDes{p, v, b}}:
      Bool.and(ok.go(g, OP{p}), ok.go(g, OE{b}))
    case 1n+g OE{A.EPar{xs, vs, b}}:
      Bool.and(ok.go(g, OEs{vs}), ok.go(g, OE{b}))
    case 1n+g OE{A.EMat{xs, cs}}:
      ok.go(g, OCs{cs})
    case 1n+g OE{e}:
      True{}
    case 1n+g OEs{Nil{}}:
      True{}
    case 1n+g OEs{Con{e, r}}:
      Bool.and(ok.go(g, OE{e}), ok.go(g, OEs{r}))
    case 1n+g OP{A.PErr{}}:
      False{}
    case 1n+g OP{A.PCtr{n, ps}}:
      ok.go(g, OPs{ps})
    case 1n+g OP{A.PNat{n, p}}:
      ok.go(g, OP{p})
    case 1n+g OP{p}:
      True{}
    case 1n+g OPs{Nil{}}:
      True{}
    case 1n+g OPs{Con{p, r}}:
      Bool.and(ok.go(g, OP{p}), ok.go(g, OPs{r}))
    case 1n+g OCs{Nil{}}:
      True{}
    case 1n+g OCs{Con{A.Case{ps, b}, r}}:
      Bool.and(ok.go(g, OPs{ps}), Bool.and(ok.go(g, OE{b}), ok.go(g, OCs{r})))

def ok.e(e: A.Ex) -> Bool:
  ok.go(1000000n, OE{e})

def ok.ps(ps: List<&2, A.Par>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{A.Par{q, n, t}, r}:
      Bool.and(ok.e(t), ok.ps(r))

def ok.cs(cs: List<&2, A.Ctr>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{A.Ctr{n, fs}, r}:
      Bool.and(ok.ps(fs), ok.cs(r))

def ok.d(d: A.Decl) -> Bool:
  match d:
    case A.DImp{p, a}:
      True{}
    case A.DTyp{n, ps, k, cs}:
      Bool.and(ok.ps(ps), Bool.and(ok.e(k), ok.cs(cs)))
    case A.DDef{n, u, ps, t, b}:
      Bool.and(ok.ps(ps), Bool.and(ok.e(t), ok.e(b)))
    case A.DLaw{n, t}:
      ok.e(t)
    case A.DErr{m}:
      False{}

# every declaration was read whole
def ok(ds: List<&2, A.Decl>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, r}:
      Bool.and(ok.d(d), ok(r))

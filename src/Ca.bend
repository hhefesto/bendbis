import Base
import ./Text.bend as T
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Check.bend as K
import ./Cb.bend as Cb
import ./Rt.bend as Rt

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Ca: compiler analysis, intrinsics, facts, matches and ANF (DESIGN.md,
# "Milestone 5", layers 3-6 between Cb and Em). Every function is pure over
# Es (comp.ts's FL tables past file_book), keeping upstream's exact probe,
# fact, name and table order.

# Intrinsics (OPERATIONS, comp.ts L135-245)
# -----------------------------------------

type Intr is Data:
  IntrNo{}
  IntrArr{}
  Intr1{c: String}
  Intr2{c0: String, c1: String}

def intr.u32(+s: String) -> Intr:
  Bool.pick(Intr, String.eq(s, "add"), Intr1{"U32_BIN($0, +, $1)"},
  Bool.pick(Intr, String.eq(s, "sub"), Intr1{"U32_BIN($0, -, $1)"},
  Bool.pick(Intr, String.eq(s, "and"), Intr1{"U32_BIN($0, &, $1)"},
  Bool.pick(Intr, String.eq(s, "or"), Intr1{"U32_BIN($0, |, $1)"},
  Bool.pick(Intr, String.eq(s, "xor"), Intr1{"U32_BIN($0, ^, $1)"},
  Bool.pick(Intr, String.eq(s, "is_eq"), Intr1{"U32_BIN($0, ==, $1)"},
  Bool.pick(Intr, String.eq(s, "is_ne"), Intr1{"U32_BIN($0, !=, $1)"},
  Bool.pick(Intr, String.eq(s, "is_lt"), Intr1{"U32_BIN($0, <, $1)"},
  Bool.pick(Intr, String.eq(s, "is_le"), Intr1{"U32_BIN($0, <=, $1)"},
  Bool.pick(Intr, String.eq(s, "is_gt"), Intr1{"U32_BIN($0, >, $1)"},
  Bool.pick(Intr, String.eq(s, "is_ge"), Intr1{"U32_BIN($0, >=, $1)"},
  Bool.pick(Intr, String.eq(s, "mul"), Intr1{"U32_BIN($0, *, $1)"},
  Bool.pick(Intr, String.eq(s, "pow"), Intr1{"u32_pow($0, $1)"},
  Bool.pick(Intr, String.eq(s, "log2"), Intr1{"(31 - clz((u32)$0 | 1))"},
  Bool.pick(Intr, String.eq(s, "popcount"), Intr1{"popcount((u32)$0)"},
  Bool.pick(Intr, String.eq(s, "div"), Intr1{"((u32)($1) == 0 ? 0 : (u64)U32_QUO((u32)($0), (u32)($1)))"},
  Bool.pick(Intr, String.eq(s, "mod"), Intr1{"((u32)($1) == 0 ? $0 : U32_BIN($0, -, U32_QUO((u32)($0), (u32)($1)) * $1))"},
  Bool.pick(Intr, String.eq(s, "inc"), Intr1{"U32_BIN($0, +, 1)"},
  Bool.pick(Intr, String.eq(s, "shl"), Intr1{"U32_BIN($0, <<, 1)"},
  Bool.pick(Intr, String.eq(s, "shr"), Intr1{"U32_BIN($0, >>, 1)"},
  Bool.pick(Intr, String.eq(s, "shln"), Intr1{"($1 >= 32 ? 0 : U32_BIN($0, <<, $1))"},
  Bool.pick(Intr, String.eq(s, "shrn"), Intr1{"($1 >= 32 ? 0 : U32_BIN($0, >>, $1))"},
  Bool.pick(Intr, String.eq(s, "not"), Intr1{"((u64)~(u32)($0))"},
  Bool.pick(Intr, String.eq(s, "is_zero"), Intr1{"U32_BIN($0, ==, 0)"},
  Bool.pick(Intr, String.eq(s, "cmp"), Intr1{"(U32_BIN($0, >, $1) + U32_BIN($0, >=, $1))"},
  Bool.pick(Intr, String.eq(s, "to_f32"), Intr1{"f32_rewrap((f32)(u32)($0))"},
  Bool.pick(Intr, String.eq(s, "to_nat"), Intr1{"((u64)($0))"},
  Bool.pick(Intr, String.eq(s, "from_nat"), Intr1{"((u64)(u32)($0))"}, IntrNo{}))))))))))))))))))))))))))))

def is.f32.u1(+s: String) -> Bool:
  Cb.str.in(["sqrt", "exp", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "floor", "ceil", "trunc"], s)

def intr.f32(+s: String) -> Intr:
  Bool.pick(Intr, String.eq(s, "from_nat"), Intr1{"f32_rewrap((f32)($0))"},
  Bool.pick(Intr, String.eq(s, "add"), Intr1{"f32_rewrap(f32_unbox($0) + f32_unbox($1))"},
  Bool.pick(Intr, String.eq(s, "sub"), Intr1{"f32_rewrap(f32_unbox($0) - f32_unbox($1))"},
  Bool.pick(Intr, String.eq(s, "mul"), Intr1{"f32_rewrap(f32_unbox($0) * f32_unbox($1))"},
  Bool.pick(Intr, String.eq(s, "div"), Intr1{"f32_rewrap(f32_unbox($0) / f32_unbox($1))"},
  Bool.pick(Intr, String.eq(s, "neg"), Intr1{"f32_rewrap(-f32_unbox($0))"},
  Bool.pick(Intr, String.eq(s, "is_eq"), Intr1{"((u64)(f32_unbox($0) == f32_unbox($1)))"},
  Bool.pick(Intr, String.eq(s, "is_ne"), Intr1{"((u64)(f32_unbox($0) != f32_unbox($1)))"},
  Bool.pick(Intr, String.eq(s, "is_lt"), Intr1{"((u64)(f32_unbox($0) < f32_unbox($1)))"},
  Bool.pick(Intr, String.eq(s, "is_le"), Intr1{"((u64)(f32_unbox($0) <= f32_unbox($1)))"},
  Bool.pick(Intr, String.eq(s, "is_gt"), Intr1{"((u64)(f32_unbox($0) > f32_unbox($1)))"},
  Bool.pick(Intr, String.eq(s, "is_ge"), Intr1{"((u64)(f32_unbox($0) >= f32_unbox($1)))"},
  Bool.pick(Intr, is.f32.u1(s), Intr1{"f32_rewrap((f32)" ++ s ++ "(f32_unbox($0)))"},
  Bool.pick(Intr, String.eq(s, "abs"), Intr1{"f32_rewrap((f32)fabs(f32_unbox($0)))"},
  Bool.pick(Intr, String.eq(s, "atan2"), Intr1{"f32_rewrap((f32)atan2(f32_unbox($0), f32_unbox($1)))"},
  Bool.pick(Intr, String.eq(s, "pow"), Intr1{"f32_rewrap((f32)pow(f32_unbox($0), f32_unbox($1)))"},
  Bool.pick(Intr, String.eq(s, "mod"), Intr1{"f32_rewrap((f32)fmod(f32_unbox($0), f32_unbox($1)))"},
  Bool.pick(Intr, String.eq(s, "to_u32"), Intr1{"f32_to_u32($0)"},
  Bool.pick(Intr, String.eq(s, "bits"), Intr1{"$0"},
  Bool.pick(Intr, String.eq(s, "show"), Intr1{"f32_show(e, $0)"},
  Bool.pick(Intr, String.eq(s, "read"), Intr1{"f32_read(e, $0)"}, IntrNo{})))))))))))))))))))))

def intr.nat(+s: String) -> Intr:
  Bool.pick(Intr, String.eq(s, "add"), Intr1{"nat_chk(e, $0 + $1)"},
  Bool.pick(Intr, String.eq(s, "double"), Intr1{"nat_chk(e, $0 + $0)"},
  Bool.pick(Intr, String.eq(s, "mul"), Intr1{"nat_mul(e, $0, $1)"},
  Bool.pick(Intr, String.eq(s, "cmp"), Intr1{"(($0 > $1) + ($0 >= $1))"},
  Bool.pick(Intr, String.eq(s, "sub"), Intr1{"($0 < $1 ? 0 : $0 - $1)"},
  Bool.pick(Intr, String.eq(s, "is_lt"), Intr1{"($0 < $1)"},
  Bool.pick(Intr, String.eq(s, "min"), Intr1{"($0 < $1 ? $0 : $1)"},
  Bool.pick(Intr, String.eq(s, "max"), Intr1{"($0 > $1 ? $0 : $1)"},
  Bool.pick(Intr, String.eq(s, "divmod"), Intr2{"($1 == 0 ? 0 : $0 / $1)", "($1 == 0 ? $0 : $0 % $1)"}, IntrNo{})))))))))

def intr.atom(+s: String) -> Intr:
  Bool.pick(Intr, String.eq(s, "cas"), Intr2{"$0", "a32_cmpx(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2, (u32)$3)"},
  Bool.pick(Intr, Cb.str.in(["add", "min", "max", "and", "or", "xor", "exch", "fadd"], s), Intr2{"$0", "a32_" ++ s ++ "(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2)"}, IntrNo{}))

def intr.arr(+s: String) -> Intr:
  Bool.pick(Intr, Cb.str.in(["new", "set", "get", "get_unchecked", "swap", "size"], s), IntrArr{},
  Bool.pick(Intr, String.eq(s, "clone"), Intr2{"$0", "blk_copy(e, $0)"},
  Bool.pick(Intr, String.starts_with(s, "atomic."), intr.atom(String.drop(s, 7n)), IntrNo{})))

def intr.raw(+k: String) -> Intr:
  Bool.pick(Intr, String.starts_with(k, "U32."), intr.u32(String.drop(k, 4n)),
  Bool.pick(Intr, String.starts_with(k, "F32."), intr.f32(String.drop(k, 4n)),
  Bool.pick(Intr, String.starts_with(k, "Nat."), intr.nat(String.drop(k, 4n)),
  Bool.pick(Intr, String.starts_with(k, "Array."), intr.arr(String.drop(k, 6n)),
  Bool.pick(Intr, String.eq(k, "Map.msb.u"), Intr1{"map_msb_u($0, $1)"},
  Bool.pick(Intr, String.eq(k, "Map.bit"), Intr2{"$0", "map_bit(e, $0, $1)"},
  Bool.pick(Intr, String.eq(k, "Bool.or"), Intr1{"(($0) | ($1))"},
  Bool.pick(Intr, String.eq(k, "Bool.xor"), Intr1{"(($0) ^ ($1))"}, IntrNo{}))))))))

def intr.c(+bk: Cb.Bk, +k: String) -> Intr:
  Bool.pick(Intr, Cb.intr.of(bk, k), intr.raw(k), IntrNo{})

# tpl: replace $0..$9 in t with xs[0..9]
def list.nth(-A: Data, xs: List<&2, A>, n: Nat, d: A) -> A:
  match xs n:
    case Nil{} _:
      d
    case Con{x, r} 0n:
      x
    case Con{x, r} 1n+m:
      list.nth(A, r, m, d)

def tpl.go(+fuel: Nat, cs: List<&2, U32>, +xs: List<&2, String>, +acc: List<&2, U32>) -> List<&2, U32>:
  match fuel cs:
    case 0n _:
      List.reverse(&2, U32, acc)
    case _ Nil{}:
      List.reverse(&2, U32, acc)
    case 1n+f Con{36, Con{+d, +r}}:
      +is_d = Bool.and(U32.is_ge(d, 48), U32.is_le(d, 57))
      +arg = List.reverse(&2, U32, T.cps.of(list.nth(String, xs, U32.to_nat((d - 48 : U32)), "")))
      tpl.go(f, Bool.pick(List<&2, U32>, is_d, r, Con{d, r}), xs, Bool.pick(List<&2, U32>, is_d, List.append(&2, U32, arg, acc), 36 <> acc))
    case 1n+f Con{c, r}:
      tpl.go(f, r, xs, c <> acc)

def tpl(t: String, +xs: List<&2, String>) -> String:
  T.str.cps(tpl.go(4294967295n, T.cps.of(t), xs, Nil{}))

# Constant cell evaluation for emit_tab (row_val, comp.ts L2524-2541)
# -------------------------------------------------------------------

type Cell is Data:
  CellNo{}
  CellU{u: U32}
  CellN{n: Nat}
  CellF{u: U32}
  CellB{z: Bool}

def cell.u32(c: Cell) -> Maybe<&2, U32>:
  match c:
    case CellU{u}:
      Some{u}
    case CellN{n}:
      Some{U32.from_nat(n)}
    case CellB{True{}}:
      Some{1}
    case CellB{False{}}:
      Some{0}
    case _:
      None{}

def cell.nat(c: Cell) -> Maybe<&2, Nat>:
  match c:
    case CellN{n}:
      Some{n}
    case CellU{u}:
      Some{U32.to_nat(u)}
    case CellB{True{}}:
      Some{1n}
    case CellB{False{}}:
      Some{0n}
    case _:
      None{}

def cell.f32(c: Cell) -> Maybe<&2, U32>:
  match c:
    case CellF{u}:
      Some{u}
    case CellU{u}:
      Some{Rt.of_u32(u)}
    case CellN{n}:
      Some{Rt.of_nat(n)}
    case _:
      None{}

def cell.bool(c: Cell) -> Maybe<&2, Bool>:
  match c:
    case CellB{z}:
      Some{z}
    case CellU{u}:
      Some{U32.is_ne(u, 0)}
    case CellN{n}:
      Some{Bool.not(Nat.is_eq(n, 0n))}
    case _:
      None{}

def row.u2(+op: String, a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Cell:
  match a b:
    case Some{+x} Some{+y}:
      Bool.pick(Cell, String.eq(op, "add"), CellU{(x + y : U32)},
      Bool.pick(Cell, String.eq(op, "sub"), CellU{(x - y : U32)},
      Bool.pick(Cell, String.eq(op, "and"), CellU{U32.and(x, y)},
      Bool.pick(Cell, String.eq(op, "or"), CellU{U32.or(x, y)},
      Bool.pick(Cell, String.eq(op, "xor"), CellU{U32.xor(x, y)},
      Bool.pick(Cell, String.eq(op, "mul"), CellU{(x * y : U32)},
      Bool.pick(Cell, String.eq(op, "div"), CellU{Bool.pick(U32, U32.is_eq(y, 0), 0, U32.div(x, y))},
      Bool.pick(Cell, String.eq(op, "mod"), CellU{Bool.pick(U32, U32.is_eq(y, 0), x, U32.mod(x, y))},
      Bool.pick(Cell, String.eq(op, "shln"), CellU{Bool.pick(U32, U32.is_ge(y, 32), 0, U32.shln(x, U32.to_nat(y)))},
      Bool.pick(Cell, String.eq(op, "shrn"), CellU{Bool.pick(U32, U32.is_ge(y, 32), 0, U32.shrn(x, U32.to_nat(y)))},
      Bool.pick(Cell, String.eq(op, "is_eq"), CellB{U32.is_eq(x, y)},
      Bool.pick(Cell, String.eq(op, "is_ne"), CellB{U32.is_ne(x, y)},
      Bool.pick(Cell, String.eq(op, "is_lt"), CellB{U32.is_lt(x, y)},
      Bool.pick(Cell, String.eq(op, "is_le"), CellB{U32.is_le(x, y)},
      Bool.pick(Cell, String.eq(op, "is_gt"), CellB{U32.is_gt(x, y)},
      Bool.pick(Cell, String.eq(op, "is_ge"), CellB{U32.is_ge(x, y)}, CellNo{}))))))))))))))))
    case _ _:
      CellNo{}

def row.u1(+op: String, a: Maybe<&2, U32>) -> Cell:
  match a:
    case Some{+x}:
      Bool.pick(Cell, String.eq(op, "inc"), CellU{(x + 1 : U32)},
      Bool.pick(Cell, String.eq(op, "shl"), CellU{U32.shln(x, 1n)},
      Bool.pick(Cell, String.eq(op, "shr"), CellU{U32.shrn(x, 1n)},
      Bool.pick(Cell, String.eq(op, "not"), CellU{U32.not(x)},
      Bool.pick(Cell, String.eq(op, "is_zero"), CellB{U32.is_eq(x, 0)},
      Bool.pick(Cell, String.eq(op, "to_f32"), CellF{Rt.of_u32(x)},
      Bool.pick(Cell, String.eq(op, "to_nat"), CellN{U32.to_nat(x)},
      Bool.pick(Cell, String.eq(op, "from_nat"), CellU{x}, CellNo{}))))))))
    case None{}:
      CellNo{}

def row.f2(+op: String, a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Cell:
  match a b:
    case Some{+x} Some{+y}:
      Bool.pick(Cell, String.eq(op, "add"), CellF{Rt.f2(1, x, y)},
      Bool.pick(Cell, String.eq(op, "sub"), CellF{Rt.f2(2, x, y)},
      Bool.pick(Cell, String.eq(op, "mul"), CellF{Rt.f2(3, x, y)},
      Bool.pick(Cell, String.eq(op, "div"), CellF{Rt.f2(4, x, y)},
      Bool.pick(Cell, String.eq(op, "mod"), CellF{Rt.f2(5, x, y)},
      Bool.pick(Cell, String.eq(op, "is_eq"), CellB{Rt.cmp(11, x, y)},
      Bool.pick(Cell, String.eq(op, "is_ne"), CellB{Rt.cmp(12, x, y)},
      Bool.pick(Cell, String.eq(op, "is_lt"), CellB{Rt.cmp(13, x, y)},
      Bool.pick(Cell, String.eq(op, "is_le"), CellB{Rt.cmp(14, x, y)},
      Bool.pick(Cell, String.eq(op, "is_gt"), CellB{Rt.cmp(15, x, y)},
      Bool.pick(Cell, String.eq(op, "is_ge"), CellB{Rt.cmp(16, x, y)}, CellNo{})))))))))))
    case _ _:
      CellNo{}

def row.f1(+op: String, +c: Cell) -> Cell:
  Bool.pick(Cell, String.eq(op, "neg"),
    Maybe.default(&2, Cell, Maybe.map(&2, U32, Cell, u => CellF{Rt.f1(21, u)}, cell.f32(c)), CellNo{}),
    Bool.pick(Cell, String.eq(op, "from_nat"),
      Maybe.default(&2, Cell, Maybe.map(&2, Nat, Cell, n => CellF{Rt.of_nat(n)}, cell.nat(c)), CellNo{}),
      CellNo{}))

def row.n2(+op: String, a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Cell:
  match a b:
    case Some{+x} Some{+y}:
      Bool.pick(Cell, String.eq(op, "sub"), CellN{Nat.sub(x, y)},
      Bool.pick(Cell, String.eq(op, "is_lt"), CellB{Nat.is_lt(x, y)},
      Bool.pick(Cell, String.eq(op, "min"), CellN{Bool.pick(Nat, Nat.is_lt(x, y), x, y)},
      Bool.pick(Cell, String.eq(op, "max"), CellN{Bool.pick(Nat, Nat.is_gt(x, y), x, y)}, CellNo{}))))
    case _ _:
      CellNo{}

def row.b2(+op: String, a: Maybe<&2, Bool>, b: Maybe<&2, Bool>) -> Cell:
  match a b:
    case Some{+x} Some{+y}:
      Bool.pick(Cell, String.eq(op, "or"), CellB{Bool.or(x, y)},
      Bool.pick(Cell, String.eq(op, "xor"), CellB{Bool.xor(x, y)}, CellNo{}))
    case _ _:
      CellNo{}

def row.op.at(ok: Bool, +k: String, xs: List<&2, Cell>) -> Cell:
  match ok xs:
    case False{} _:
      CellNo{}
    case True{} Con{+a, Nil{}}:
      Bool.pick(Cell, String.starts_with(k, "U32."), row.u1(String.drop(k, 4n), cell.u32(a)),
      Bool.pick(Cell, String.starts_with(k, "F32."), row.f1(String.drop(k, 4n), a), CellNo{}))
    case True{} Con{+a, Con{+b, Nil{}}}:
      Bool.pick(Cell, String.starts_with(k, "U32."), row.u2(String.drop(k, 4n), cell.u32(a), cell.u32(b)),
      Bool.pick(Cell, String.starts_with(k, "F32."), row.f2(String.drop(k, 4n), cell.f32(a), cell.f32(b)),
      Bool.pick(Cell, String.starts_with(k, "Nat."), row.n2(String.drop(k, 4n), cell.nat(a), cell.nat(b)),
      Bool.pick(Cell, String.starts_with(k, "Bool."), row.b2(String.drop(k, 5n), cell.bool(a), cell.bool(b)), CellNo{}))))
    case True{} _:
      CellNo{}

def row.op(+bk: Cb.Bk, +k: String, xs: List<&2, Cell>) -> Cell:
  row.op.at(Cb.intr.of(bk, k), k, xs)

# Names, cls_fit and graph_close
# ------------------------------

def clean.ch(+c: U32) -> U32:
  Bool.pick(U32, Cb.is.alnum(c), c, 95)

def clean.go(cs: List<&2, U32>) -> List<&2, U32>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, r}:
      clean.ch(c) <> clean.go(r)

def name.clean(k: String) -> String:
  T.str.cps(clean.go(T.cps.of(k)))

def drop.under(cs: List<&2, U32>) -> List<&2, U32>:
  match cs:
    case Con{95, r}:
      drop.under(r)
    case cs:
      cs

def clean.base(k: String) -> String:
  T.str.cps(drop.under(clean.go(T.cps.of(k))))

def cls.go(fuel: Nat, done: Bool, +w: U32, +p: U32, +k: U32) -> U32:
  match fuel done:
    case 0n _:
      k
    case _ True{}:
      k
    case 1n+f False{}:
      +p2 = U32.shln(p, 1n)
      cls.go(f, U32.is_ge(p2, w), w, p2, (k + 1 : U32))

def cls.fit(+words: U32) -> U32:
  Bool.pick(U32, U32.is_gt(words, 1), cls.go(32n, False{}, words, 1, 0), 0)

def log2.u32(+n: U32) -> U32:
  cls.go(32n, U32.is_ge(1, n), n, 1, 0)

type Edge is Data:
  Edge{a: String, b: String}

type GcS is Data:
  GcS{seen: Map<&2, Bool>, q: List<&2, String>}

def gcs.seen(+g: GcS) -> Map<&2, Bool>:
  match g:
    case GcS{s, q}:
      s

def gcs.q(+g: GcS) -> List<&2, String>:
  match g:
    case GcS{s, q}:
      q

def edge.add(es: List<&2, Edge>, +m: Map<&2, List<&2, String>>) -> Map<&2, List<&2, String>>:
  match es:
    case Nil{}:
      m
    case Con{Edge{+a, b}, r}:
      +old = C.mp.get(List<&2, String>, Nil{}, m, a)
      edge.add(r, Map.set(&2, List<&2, String>, m, a, List.append(&2, String, old, [b])))

def gc.push.go(+fuel: Nat, bs: List<&2, String>, +seen: Map<&2, Bool>, +q: List<&2, String>) -> GcS:
  match fuel bs:
    case 0n _:
      GcS{seen, q}
    case _ Nil{}:
      GcS{seen, q}
    case 1n+f Con{+b, r}:
      +has = C.mp.has(Bool, seen, b)
      +s2 = Bool.pick(Map<&2, Bool>, has, seen, Map.set(&2, Bool, seen, b, True{}))
      +q2 = Bool.pick(List<&2, String>, has, q, List.append(&2, String, q, [b]))
      gc.push.go(f, r, s2, q2)

def gc.go(+fuel: Nat, +adj: Map<&2, List<&2, String>>, +seen: Map<&2, Bool>, q: List<&2, String>) -> Map<&2, Bool>:
  match fuel q:
    case 0n _:
      seen
    case _ Nil{}:
      seen
    case 1n+f Con{+k, r}:
      +bs = C.mp.get(List<&2, String>, Nil{}, adj, k)
      +g = gc.push.go(4294967295n, bs, seen, r)
      gc.go(f, adj, gcs.seen(g), gcs.q(g))

def graph.close(init: List<&2, String>, edges: List<&2, Edge>) -> Map<&2, Bool>:
  +g = gc.push.go(4294967295n, init, Map.new(&2, Bool), Nil{})
  gc.go(4294967295n, edge.add(edges, Map.new(&2, List<&2, String>)), gcs.seen(g), gcs.q(g))

# Emitter file state (Es: FL tables past file_book)
# -------------------------------------------------

type Wh is Data:
  WhHot{def_k: String, w: H.H, local: Bool}
  WhCtr{def_k: String, c: W.Cr, xs: List<&2, H.H>}

type Uk is Data:
  UkDef{name: String, ffi: Bool}
  UkSpin{ukey: String, sname: String, def_k: String}

type Es is Data:
  Es{
    bk: Cb.Bk,
    st: Cb.St,
    srcs: Cb.Os,
    deps: Map<&2, List<&2, String>>,
    flats: Map<&2, Bool>,
    bangs: Cb.Os,
    sites: Map<&2, U32>,
    effs: List<&2, Cb.Ex>,
    fids: List<&2, String>,
    ids: Map<&2, String>,
    taken: Map<&2, Bool>,
    locals: Map<&2, String>,
    facts: Map<&2, Bool>,
    fn_cnt: U32,
    heat: Map<&2, Bool>,
    when: Map<&2, List<&2, Wh>>,
    uks: List<&2, Uk>,
    um: Map<&2, Bool>,
    tabs: List<&2, String>,
    tm: Map<&2, U32>,
    lits: Map<&2, U32>,
    img: List<&2, String>,
    img_n: U32,
    ty_opens: Map<&2, Bool>,
    holds_m: Map<&2, Cb.Lay>,
    err: Maybe<&2, String>
  }

def TAKEN0() -> List<&2, String>:
  ["FID_EXIT", "FID_ENTER", "FID_T", "CID_T", "$pc"]

def es.new(+bk: Cb.Bk, +fl: Cb.Fl) -> Es:
  +fb = Cb.fl.fb(fl)
  Es{
    bk,
    Cb.fl.st(fl),
    Cb.fb.srcs.os(fb),
    Cb.fb.deps.of(fb),
    Map.new(&2, Bool),
    Cb.fb.bangs.os(fb),
    Cb.fb.sites.of(fb),
    Cb.fb.effs.of(fb),
    Cb.fb.fids.of(fb),
    Map.new(&2, String),
    Cb.set.of(TAKEN0(), Map.new(&2, Bool)),
    Map.new(&2, String),
    Map.new(&2, Bool),
    0,
    Map.new(&2, Bool),
    Map.new(&2, List<&2, Wh>),
    Nil{},
    Map.new(&2, Bool),
    Nil{},
    Map.new(&2, U32),
    Map.new(&2, U32),
    Nil{},
    0,
    Map.new(&2, Bool),
    Map.new(&2, Cb.Lay),
    Cb.fl.err(fl)
  }

def es.bk(+e: Es) -> Cb.Bk:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      bk

def es.st(+e: Es) -> Cb.St:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      st

def es.st.set(e: Es, st: Cb.St) -> Es:
  match e:
    case Es{bk, s0, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}

def es.die(e: Es, m: String) -> Es:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, None{}}:
      Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, Some{m}}
    case e:
      e

def es.err(+e: Es) -> Maybe<&2, String>:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      err

def es.src.add(e: Es, +k: String) -> Es:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      Es{bk, st, Cb.os.add(srcs, k), deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}

def es.srcs(+e: Es) -> List<&2, String>:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      Cb.os.list(srcs)

def es.bangs(+e: Es) -> Cb.Os:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      bangs

def es.fids(+e: Es) -> List<&2, String>:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      fids

def es.effs(+e: Es) -> List<&2, Cb.Ex>:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      effs

def es.site(+e: Es, +k: String) -> U32:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      C.mp.get(U32, 0, sites, k)

def es.fn_cnt(+e: Es) -> U32:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      fn_cnt

# Result records (Data, never tuples)
type SEs is Data:
  SEs{s: String, es: Es}

def ses.s(+r: SEs) -> String:
  match r:
    case SEs{s, es}:
      s

def ses.es(+r: SEs) -> Es:
  match r:
    case SEs{s, es}:
      es

type HEs is Data:
  HEs{h: H.H, ch: Bool, es: Es}

def hes.h(+r: HEs) -> H.H:
  match r:
    case HEs{h, ch, es}:
      h

def hes.ch(+r: HEs) -> Bool:
  match r:
    case HEs{h, ch, es}:
      ch

def hes.es(+r: HEs) -> Es:
  match r:
    case HEs{h, ch, es}:
      es

type FnEs is Data:
  FnEs{f: Cb.Fn, es: Es}

def fnes.f(+r: FnEs) -> Cb.Fn:
  match r:
    case FnEs{f, es}:
      f

def fnes.es(+r: FnEs) -> Es:
  match r:
    case FnEs{f, es}:
      es

type LayEs is Data:
  LayEs{l: Cb.Lay, es: Es}

def layes.l(+r: LayEs) -> Cb.Lay:
  match r:
    case LayEs{l, es}:
      l

def layes.es(+r: LayEs) -> Es:
  match r:
    case LayEs{l, es}:
      es

type SpEs is Data:
  SpEs{sp: Cb.Sp, es: Es}

def spes.sp(+r: SpEs) -> Cb.Sp:
  match r:
    case SpEs{sp, es}:
      sp

def spes.es(+r: SpEs) -> Es:
  match r:
    case SpEs{sp, es}:
      es

type OpEs is Data:
  OpEs{op: Cb.Op, es: Es}

def opes.op(+r: OpEs) -> Cb.Op:
  match r:
    case OpEs{op, es}:
      op

def opes.es(+r: OpEs) -> Es:
  match r:
    case OpEs{op, es}:
      es

type UEs is Data:
  UEs{u: U32, es: Es}

def ues.u(+r: UEs) -> U32:
  match r:
    case UEs{u, es}:
      u

def ues.es(+r: UEs) -> Es:
  match r:
    case UEs{u, es}:
      es

type BEs is Data:
  BEs{z: Bool, es: Es}

def bes.z(+r: BEs) -> Bool:
  match r:
    case BEs{z, es}:
      z

def bes.es(+r: BEs) -> Es:
  match r:
    case BEs{z, es}:
      es

type BoolsEs is Data:
  BoolsEs{zs: List<&2, Bool>, es: Es}

def bses.zs(+r: BoolsEs) -> List<&2, Bool>:
  match r:
    case BoolsEs{zs, es}:
      zs

def bses.es(+r: BoolsEs) -> Es:
  match r:
    case BoolsEs{zs, es}:
      es

type LlEs is Data:
  LlEs{on: List<&2, Bool>, op: Cb.Op, es: Es}

def lles.on(+r: LlEs) -> List<&2, Bool>:
  match r:
    case LlEs{on, op, es}:
      on

def lles.op(+r: LlEs) -> Cb.Op:
  match r:
    case LlEs{on, op, es}:
      op

def lles.es(+r: LlEs) -> Es:
  match r:
    case LlEs{on, op, es}:
      es

# Probes, fun_of, lay_of, term_spine, term_open on Es
# ---------------------------------------------------

def es.probe.at(r: H.H & Cb.St, e: Es) -> HEs:
  (p, st2) = r
  HEs{p, False{}, es.st.set(e, st2)}

def es.probe(k: String, +e: Es) -> HEs:
  es.probe.at(Cb.st.probe(k, es.st(e)), e)

def es.fun(+e: Es, +k: String) -> FnEs:
  +r = Cb.fun.of(es.bk(e), k, es.st(e))
  FnEs{Cb.fns.f(r), es.st.set(e, Cb.fns.st(r))}

def es.lay(+e: Es, A: H.H) -> LayEs:
  +r = Cb.lay.of(es.bk(e), A, es.st(e))
  LayEs{Cb.lr.l(r), es.st.set(e, Cb.lr.st(r))}

def es.lay.m(e: Es, m: Maybe<&2, H.H>) -> LayEs:
  match m:
    case None{}:
      LayEs{Cb.BOX(), e}
    case Some{A}:
      es.lay(e, A)

def es.node(+e: Es, +k: String) -> LayEs:
  +r = Cb.lay.node(es.bk(e), k, es.st(e))
  LayEs{Cb.lr.l(r), es.st.set(e, Cb.lr.st(r))}

def es.el.fin(m: Maybe<&2, Cb.Lay>, st: Cb.St, e: Es) -> LayEs:
  match m:
    case Some{l}:
      LayEs{l, es.st.set(e, st)}
    case None{}:
      LayEs{Cb.BOX(), es.die(es.st.set(e, st), "an open Array element type")}

def es.el.at(r: Maybe<&2, Cb.Lay> & Cb.St, e: Es) -> LayEs:
  (m, st2) = r
  es.el.fin(m, st2, e)

def es.el(+e: Es, A: H.H) -> LayEs:
  es.el.at(Cb.lay.el(es.bk(e), A, es.st(e)), e)

def es.spine(+e: Es, tm: H.H) -> SpEs:
  +r = Cb.term.spine(es.bk(e), tm, es.st(e))
  SpEs{Cb.sps.sp(r), es.st.set(e, Cb.sps.st(r))}

def es.open(+e: Es, t: H.H) -> OpEs:
  +r = Cb.term.open(es.bk(e), t, es.st(e))
  OpEs{Cb.ops.o(r), es.st.set(e, Cb.ops.st(r))}

def es.uses.at(r: U32 & Cb.St, e: Es) -> UEs:
  (n, st2) = r
  UEs{n, es.st.set(e, st2)}

def es.uses(+e: Es, rs: List<&2, H.H>, +pid: U32) -> UEs:
  es.uses.at(Cb.rest.use(es.bk(e), rs, pid, es.st(e)), e)

def es.let.live.at(r: List<&2, Bool> & Cb.Op & Cb.St, e: Es) -> LlEs:
  (on, op, st2) = r
  LlEs{on, op, es.st.set(e, st2)}

def es.let.live(+e: Es, t: H.H) -> LlEs:
  es.let.live.at(Cb.let.live(es.bk(e), t, es.st(e)), e)

def es.let.open.at(r: H.H & Cb.St, e: Es) -> HEs:
  (l, st2) = r
  HEs{l, True{}, es.st.set(e, st2)}

def es.let.open(+e: Es, ps: List<&2, H.H>, vs: List<&2, H.H>, b: H.H, qs: List<&2, C.Q>) -> HEs:
  es.let.open.at(Cb.let.open(ps, vs, b, qs, es.st(e)), e)

def es.eta(+e: Es, t: H.H, T: H.H, n: U32) -> HEs:
  es.let.open.at(Cb.term.eta(es.bk(e), t, T, n, es.st(e)), e)

type MHEs is Data:
  MHEs{m: Maybe<&2, H.H>, es: Es}

def mhes.m(+r: MHEs) -> Maybe<&2, H.H>:
  match r:
    case MHEs{m, es}:
      m

def mhes.es(+r: MHEs) -> Es:
  match r:
    case MHEs{m, es}:
      es

def es.call.eta.at(r: Maybe<&2, H.H> & Cb.St, e: Es) -> MHEs:
  (m, st2) = r
  MHEs{m, es.st.set(e, st2)}

def es.call.eta(+e: Es, t: H.H) -> MHEs:
  es.call.eta.at(Cb.call.eta(es.bk(e), t, es.st(e)), e)

# name_id, cid_mac, seg_fid, locals, tabs, lits
# ---------------------------------------------

def id.free(fuel: Nat, hit: Bool, +taken: Map<&2, Bool>, +base: String, +id: String, +n: U32) -> String:
  match fuel hit:
    case 0n _:
      id
    case _ False{}:
      id
    case 1n+f True{}:
      +nx = base ++ "_" ++ U32.show(n)
      id.free(f, C.mp.has(Bool, taken, nx), taken, base, nx, (n + 1 : U32))

def name.id.hit(m: Maybe<&2, String>, +key: String, +pre: String, +k: String, e: Es) -> SEs:
  match m e:
    case Some{id} e:
      SEs{id, e}
    case None{} Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, +taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      +base = pre ++ name.clean(k)
      +id = id.free(4294967295n, C.mp.has(Bool, taken, base), taken, base, base, 1)
      SEs{id, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, Map.set(&2, String, ids, key, id), Map.set(&2, Bool, taken, id, True{}), locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}}

def name.id(+pre: String, +k: String, e: Es) -> SEs:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, +ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      +key = pre ++ k
      name.id.hit(C.mp.find(String, ids, key), key, pre, k, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err})

def cid.mac(k: String, e: Es) -> SEs:
  name.id("CID_", k, e)

def seg.fid(k: String, e: Es) -> SEs:
  name.id("FID_", k, e)

def es.id.known(+e: Es, +key: String) -> Bool:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      C.mp.has(String, ids, key)

def es.local.set(e: Es, +name: String, +orig: String) -> Es:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, Map.set(&2, String, locals, name, orig), facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}

def es.local.has(+e: Es, +name: String) -> Bool:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      C.mp.has(String, locals, name)

def es.local.get(+e: Es, +name: String) -> String:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      C.mp.get(String, "x", locals, name)

def es.lit.hit(m: Maybe<&2, U32>, +key: String, +exprs: List<&2, String>, e: Es) -> UEs:
  match m e:
    case Some{at} e:
      UEs{at, e}
    case None{} Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, +img_n, ty_opens, holds_m, err}:
      +n = U32.from_nat(List.length(&2, String, exprs))
      UEs{img_n, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, Map.set(&2, U32, lits, key, img_n), List.append(&2, String, List.reverse(&2, String, exprs), img), (img_n + n : U32), ty_opens, holds_m, err}}

def es.lit(e: Es, +exprs: List<&2, String>) -> UEs:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, +lits, img, img_n, ty_opens, holds_m, err}:
      +key = String.join(exprs, ", ")
      es.lit.hit(C.mp.find(U32, lits, key), key, exprs, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err})

def es.img(+e: Es) -> List<&2, String>:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      List.reverse(&2, String, img)

def es.img.len(+e: Es) -> U32:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      img_n

def es.tab.hit(m: Maybe<&2, U32>, +key: String, e: Es) -> UEs:
  match m e:
    case Some{i} e:
      UEs{i, e}
    case None{} Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, +tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      +i = U32.from_nat(List.length(&2, String, tabs))
      UEs{i, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, key <> tabs, Map.set(&2, U32, tm, key, i), lits, img, img_n, ty_opens, holds_m, err}}

def es.tab(e: Es, +key: String) -> UEs:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, +tm, lits, img, img_n, ty_opens, holds_m, err}:
      es.tab.hit(C.mp.find(U32, tm, key), key, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err})

def es.tabs(+e: Es) -> List<&2, String>:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      List.reverse(&2, String, tabs)

def es.uk.add.at(has: Bool, +key: String, u: Uk, e: Es) -> Es:
  match has e:
    case True{} e:
      e
    case False{} Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, List.append(&2, Uk, uks, [u]), Map.set(&2, Bool, um, key, True{}), tabs, tm, lits, img, img_n, ty_opens, holds_m, err}

def es.uk.add(e: Es, +key: String, u: Uk) -> Es:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, +um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      es.uk.add.at(C.mp.has(Bool, um, key), key, u, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err})

def es.uks(+e: Es) -> List<&2, Uk>:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      uks

def es.ty.open.hit(m: Maybe<&2, Bool>, +key: String, A: H.H, e: Es) -> BEs:
  match m e:
    case Some{z} e:
      BEs{z, e}
    case None{} Es{+bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      +z = Cb.ty.holds(bk, A, Cb.HpTag{["Var", "App"], False{}})
      BEs{z, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, Map.set(&2, Bool, ty_opens, key, z), holds_m, err}}

def es.ty.open(e: Es, +A: H.H) -> BEs:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, +ty_opens, holds_m, err}:
      +key = K.tkey([A])
      es.ty.open.hit(C.mp.find(Bool, ty_opens, key), key, A, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err})

def es.lay.holds.at(r: Cb.Lay & Map<&2, Cb.Lay>, bk: Cb.Bk, st: Cb.St, srcs: Cb.Os, deps: Map<&2, List<&2, String>>, flats: Map<&2, Bool>, bangs: Cb.Os, sites: Map<&2, U32>, effs: List<&2, Cb.Ex>, fids: List<&2, String>, ids: Map<&2, String>, taken: Map<&2, Bool>, locals: Map<&2, String>, facts: Map<&2, Bool>, fn_cnt: U32, heat: Map<&2, Bool>, wh: Map<&2, List<&2, Wh>>, uks: List<&2, Uk>, um: Map<&2, Bool>, tabs: List<&2, String>, tm: Map<&2, U32>, lits: Map<&2, U32>, img: List<&2, String>, img_n: U32, ty_opens: Map<&2, Bool>, err: Maybe<&2, String>) -> LayEs:
  (l, hm2) = r
  LayEs{l, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, hm2, err}}

def es.lay.holds(e: Es, A: H.H, lay: Cb.Lay, fam: String) -> LayEs:
  match e:
    case Es{+bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      es.lay.holds.at(Cb.lay.holds(bk, A, lay, fam, holds_m), bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, err)

# flat_of, flat_call, arg_key, brw_of
# -----------------------------------

def arg.key(k: String, +i: U32) -> String:
  k ++ "~" ++ U32.show(i)

type FlJ is Data:
  FlOne{k: String}
  FlHit{m: Maybe<&2, Bool>, k: String}
  FlDeps{ds: Maybe<&2, List<&2, String>>, k: String}
  FlAll{ds: List<&2, String>, k: String}
  FlChk{r: List<&2, String>, k: String}
  FlNat{z: Bool, k: String}

def fl.set(e: Es, +k: String, z: Bool) -> Es:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      Es{bk, st, srcs, deps, Map.set(&2, Bool, flats, k, z), bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}

def fl.find(+e: Es, +k: String) -> Maybe<&2, Bool>:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      C.mp.find(Bool, flats, k)

def fl.deps(+e: Es, +k: String) -> Maybe<&2, List<&2, String>>:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      C.mp.find(List<&2, String>, deps, k)

# a def with a native (src/Native.bend: the emitter's map has "native " ++
# its key) is flat, its body unread: its spin is the native
def es.native(+e: Es, +k: String) -> Bool:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      Maybe.is_some(&2, Cb.Ef, Cb.bk.ef(bk, "native " ++ k))

def flat.go(+fuel: Nat, js: List<&2, FlJ>, +ok: Bool, +e: Es) -> BEs:
  match fuel js:
    case 0n _:
      BEs{ok, e}
    case _ Nil{}:
      BEs{ok, e}
    case 1n+f Con{FlOne{+k}, r}:
      flat.go(f, FlHit{fl.find(e, k), k} <> r, ok, e)
    case 1n+f Con{FlHit{Some{z}, k}, r}:
      flat.go(f, r, z, e)
    case 1n+f Con{FlHit{None{}, +k}, r}:
      flat.go(f, FlNat{es.native(e, k), k} <> r, ok, e)
    case 1n+f Con{FlNat{True{}, +k}, r}:
      flat.go(f, r, True{}, fl.set(e, k, True{}))
    case 1n+f Con{FlNat{False{}, +k}, r}:
      +e2 = fl.set(e, k, False{})
      flat.go(f, FlDeps{fl.deps(e2, k), k} <> r, ok, e2)
    case 1n+f Con{FlDeps{None{}, k}, r}:
      flat.go(f, r, False{}, e)
    case 1n+f Con{FlDeps{Some{ds}, k}, r}:
      flat.go(f, FlAll{ds, k} <> r, True{}, e)
    case 1n+f Con{FlAll{Nil{}, +k}, r}:
      flat.go(f, r, True{}, fl.set(e, k, True{}))
    case 1n+f Con{FlAll{Con{d, dr}, k}, r}:
      flat.go(f, FlOne{d} <> FlChk{dr, k} <> r, True{}, e)
    case 1n+f Con{FlChk{dr, k}, r}:
      match ok:
        case False{}:
          flat.go(f, r, False{}, e)
        case True{}:
          flat.go(f, FlAll{dr, k} <> r, True{}, e)

def flat.of(e: Es, k: String) -> BEs:
  flat.go(4294967295n, [FlOne{k}], False{}, e)

def flat.call.sp(ckk: Maybe<&2, String>, ckb: Bool, e: Es) -> BEs:
  match ckk ckb:
    case Some{k} False{}:
      flat.of(e, k)
    case _ _:
      BEs{False{}, e}

def flat.call(e: Es, t: H.H) -> BEs:
  +s = es.spine(e, t)
  +ck = spes.sp(s)
  flat.call.sp(Cb.sp.k(ck), Cb.sp.b(ck), spes.es(s))

# Facts and facts_hot (comp.ts L1254-1337)
# ----------------------------------------

def fact(+e: Es, kind: String, k: String) -> Bool:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      C.mp.has(Bool, facts, kind ++ " " ++ k)

def is.arr.wnf(w: H.H) -> Bool:
  match w:
    case H.HAdt{"Array", x, r, s}:
      True{}
    case _:
      False{}

def is.arr.adt(+bk: Cb.Bk, A: H.H) -> Bool:
  is.arr.wnf(Cb.ty.wnf(Cb.bk.w(bk), A))

def brw.go(+bk: Cb.Bk, +e: Es, +k: String, +done: Bool, ls: List<&2, Cb.Lay>, ds: List<&2, Cb.Dom>, +i: U32) -> List<&2, Bool>:
  match ls ds:
    case Con{l, lr} Con{d, dr}:
      +ok = Bool.and(done, Bool.and(Cb.ki.has_box(Cb.lay.ks(l)), Bool.and(Bool.not(is.arr.adt(bk, Cb.dom.A(d))), Bool.not(fact(e, "own", arg.key(k, i))))))
      ok <> brw.go(bk, e, k, done, lr, dr, (i + 1 : U32))
    case _ _:
      Nil{}

def brw.of(e: Es, +k: String) -> BoolsEs:
  +r = es.fun(e, k)
  +f = fnes.f(r)
  +e2 = fnes.es(r)
  +bk = es.bk(e2)
  +done = Cb.td.done(Cb.bk.td(bk, k))
  BoolsEs{brw.go(bk, e2, k, done, Cb.fn.lays.of(f), Cb.fn.live(f), 0), e2}

type Fins is Data:
  Fins{added: Bool, ws: List<&2, Wh>, es: Es}

def fins.added(+x: Fins) -> Bool:
  match x:
    case Fins{a, ws, es}:
      a

def fins.ws(+x: Fins) -> List<&2, Wh>:
  match x:
    case Fins{a, ws, es}:
      ws

def fins.es(+x: Fins) -> Es:
  match x:
    case Fins{a, ws, es}:
      es

def es.fact.ins.at(has: Bool, +key: String, e: Es) -> Fins:
  match has e:
    case True{} e:
      Fins{False{}, Nil{}, e}
    case False{} Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, +fn_cnt, heat, +wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      +ws = C.mp.get(List<&2, Wh>, Nil{}, wh, key)
      Fins{True{}, ws, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, Map.set(&2, Bool, facts, key, True{}), (fn_cnt + 1 : U32), heat, Map.set(&2, List<&2, Wh>, wh, key, Nil{}), uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}}

def es.fact.ins(e: Es, +key: String) -> Fins:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, +facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      es.fact.ins.at(C.mp.has(Bool, facts, key), key, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err})

def es.when.push(e: Es, +key: String, w: Wh) -> Es:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, +wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      +old = C.mp.get(List<&2, Wh>, Nil{}, wh, key)
      Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, Map.set(&2, List<&2, Wh>, wh, key, List.append(&2, Wh, old, [w])), uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}

def es.heat.ins.at(has: Bool, +key: String, e: Es) -> BEs:
  match has e:
    case True{} e:
      BEs{True{}, e}
    case False{} Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      BEs{False{}, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, Map.set(&2, Bool, heat, key, True{}), wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}}

def es.heat.ins(e: Es, +key: String) -> BEs:
  match e:
    case Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, +heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      es.heat.ins.at(C.mp.has(Bool, heat, key), key, Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err})

def bool.str(z: Bool) -> String:
  Bool.pick(String, z, "true", "false")

def opt.tkey(B: Maybe<&2, H.H>) -> String:
  match B:
    case None{}:
      ""
    case Some{t}:
      K.tkey([t])

def heat.key(+def_k: String, +force: Bool, +local: Bool, B: Maybe<&2, H.H>) -> String:
  def_k ++ " " ++ bool.str(force) ++ " " ++ bool.str(local) ++ " " ++ opt.tkey(B)

def term.apply1.at(f: H.H, +real: Map<&2, W.Td>, x: H.H) -> H.H:
  match f:
    case H.HLam{k, i, cl, s, q}:
      W.apc(real, cl, x)
    case f2:
      H.HApp{f2, x, C.NoSp{}}

def term.apply1(+real: Map<&2, W.Td>, fn: H.H, x: H.H) -> H.H:
  term.apply1.at(H.h.strip(fn), real, x)

def term.apply.all(+real: Map<&2, W.Td>, xs: List<&2, H.H>, b: H.H) -> H.H:
  match xs:
    case Nil{}:
      b
    case Con{x, r}:
      term.apply.all(real, r, term.apply1(real, b, x))

def term.unapp.hd(fuel: Nat, t: H.H) -> H.H:
  match fuel t:
    case 1n+f H.HApp{g, x, s}:
      term.unapp.hd(f, g)
    case _ t:
      t

def td.v_opt(t: W.Td) -> Maybe<&2, H.H>:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      v
    case _:
      None{}

def es.tag1.st(st: Cb.St, e: Es, t: H.H) -> HEs:
  match st:
    case Cb.St{pn, tg, lid, os, fs, ls, nd, um}:
      +r = Cb.rt.one(t, tg)
      HEs{Cb.hs.head(Cb.hs.hs(r)), True{}, es.st.set(e, Cb.St{pn, Cb.hs.n(r), lid, os, fs, ls, nd, um})}

def es.tag1(+e: Es, t: H.H) -> HEs:
  es.tag1.st(es.st(e), e, t)

type FamR is Data:
  FamHit{rk: String, fam: H.H, all: List<&2, H.H>, es: Es}
  FamNo{es: Es}

def fam.hd(hd: H.H, +rk: String, all: List<&2, H.H>, e: Es) -> FamR:
  match hd:
    case H.HMat{mk, mh, mm, ms}:
      +tr = es.tag1(e, H.HMat{mk, mh, mm, ms})
      FamHit{rk, hes.h(tr), all, hes.es(tr)}
    case _:
      FamNo{e}

def fam.v(vo: Maybe<&2, H.H>, +rk: String, +all: List<&2, H.H>, +e: Es) -> FamR:
  match vo:
    case None{}:
      FamNo{e}
    case Some{v}:
      +hd = Cb.cf.strip(term.unapp.hd(4294967295n, term.apply.all(Cb.bk.real(es.bk(e)), all, v)))
      fam.hd(hd, rk, all, e)

def fam.spt(spt: H.H, all: List<&2, H.H>, +e: Es) -> FamR:
  match spt:
    case H.HRef{+rk, s, b}:
      fam.v(td.v_opt(Cb.bk.td(es.bk(e), rk)), rk, all, e)
    case _:
      FamNo{e}

def fam.check(+e: Es, w: H.H) -> FamR:
  match w:
    case H.HApp{g, x, s}:
      +sr = es.spine(e, H.HApp{g, x, s})
      +m = spes.sp(sr)
      fam.spt(Cb.sp.t(m), Cb.sp.all(m), spes.es(sr))
    case _:
      FamNo{e}

def dom.at(ds: List<&2, Cb.Dom>, n: Nat) -> Maybe<&2, Cb.Dom>:
  match ds n:
    case Nil{} _:
      None{}
    case Con{d, r} 0n:
      Some{d}
    case Con{d, r} 1n+m:
      dom.at(r, m)

def dom.is.arg(m: Maybe<&2, Cb.Dom>, +wk: String) -> Bool:
  match m:
    case Some{Cb.Dom{q, +dk, A}}:
      Bool.and(String.eq(dk, wk), Bool.not(Cb.dom.live(Cb.Dom{q, dk, A})))
    case None{}:
      False{}

def hot.var.arg(+bk: Cb.Bk, +def_k: String, +wk: String, +wi: U32, +local: Bool) -> Bool:
  match local:
    case True{}:
      False{}
    case False{}:
      +ds = Cb.tu.doms(Cb.tele.unbind(Cb.bk.w(bk), Cb.td.def_T(Cb.bk.td(bk, def_k))))
      dom.is.arg(dom.at(ds, U32.to_nat(wi)), wk)

type FcJ is Data:
  FcAdd{kind: String, k: String}
  FcWhen{kind: String, k: String, w: Wh}
  FcWhs{ws: List<&2, Wh>}
  FcHot{def_k: String, B: Maybe<&2, H.H>, force: Bool, local: Bool}
  FcSeen{seen: Bool, def_k: String, B: Maybe<&2, H.H>, force: Bool, local: Bool}
  FcHotW{def_k: String, w: Maybe<&2, H.H>, force: Bool, local: Bool}
  FcHotList{def_k: String, xs: List<&2, H.H>, force: Bool, local: Bool}
  FcFamChk{fr: FamR, def_k: String, t: H.H, local: Bool}
  FcFamTry{def_k: String, rk: String, fam: H.H, local: Bool}
  FcAdtForce{def_k: String, ak: String, xs: List<&2, H.H>, local: Bool}
  FcCtrs{def_k: String, cs: List<&2, W.Cr>, xs: List<&2, H.H>}
  FcCtr{def_k: String, c: W.Cr, xs: List<&2, H.H>}

type HotO is Data:
  HotO{js: List<&2, FcJ>, es: Es}

def hoto.js(+h: HotO) -> List<&2, FcJ>:
  match h:
    case HotO{js, es}:
      js

def hoto.es(+h: HotO) -> Es:
  match h:
    case HotO{js, es}:
      es

def hot.other(t: H.H, +def_k: String, +local: Bool, r: List<&2, FcJ>, +e: Es) -> HotO:
  match t:
    case H.HMat{mk, mh, mm, ms}:
      +kd = Cb.kids.of(es.bk(e), H.HMat{mk, mh, mm, ms}, es.st(e))
      HotO{FcHotList{def_k, Cb.kd.ts(kd), True{}, local} <> r, es.st.set(e, Cb.kd.st(kd))}
    case H.HVar{+wk, +wi, ws}:
      +is_arg = hot.var.arg(es.bk(e), def_k, wk, wi, local)
      +jb : FcJ = Bool.pick(FcJ, is_arg, FcAdd{"arg", arg.key(def_k, wi)}, FcAdd{"open", ""})
      HotO{jb <> r, e}
    case t2:
      +tg = Cb.h.tag(t2)
      +is_open = Cb.str.in(["All", "Var", "App"], tg)
      +is_ok = Cb.str.in(["Typ", "Qnt", "Qua", "Min", "Eql", "Rfl", "Lit", "Ctr", "Efq", "Ref"], tg)
      +more : List<&2, FcJ> = Bool.pick(List<&2, FcJ>, is_open, [FcAdd{"open", ""}], Nil{})
      +e2 = Bool.pick(Es, Bool.or(is_open, is_ok), e, es.die(e, "a type the C facts cannot read (" ++ tg ++ ")"))
      HotO{List.append(&2, FcJ, more, r), e2}

def all.live(ds: List<&2, Cb.Dom>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, r}:
      Bool.and(Cb.dom.live(d), all.live(r))

def ctr.tail.xs(+bk: Cb.Bk, c: W.Cr, xs: List<&2, H.H>) -> List<&2, Cb.Dom>:
  match c:
    case W.Cr{k, n, T, f}:
      Cb.last.n(Cb.Dom, Cb.tu.doms(Cb.tele.unbind(Cb.bk.w(bk), Cb.tele.fill(Cb.bk.w(bk), T, xs))), n)

def fc.go(+fuel: Nat, js: List<&2, FcJ>, +e: Es) -> Es:
  match fuel js:
    case 0n _:
      e
    case _ Nil{}:
      e
    case 1n+f Con{FcAdd{kind, k}, r}:
      +fi = es.fact.ins(e, kind ++ " " ++ k)
      fc.go(f, FcWhs{fins.ws(fi)} <> r, fins.es(fi))
    case 1n+f Con{FcWhen{+kind, +k, +w}, r}:
      +has = fact(e, kind, k)
      +e2 = Bool.pick(Es, has, e, es.when.push(e, kind ++ " " ++ k, w))
      +more : List<&2, FcJ> = Bool.pick(List<&2, FcJ>, has, [FcWhs{[w]}], Nil{})
      fc.go(f, List.append(&2, FcJ, more, r), e2)
    case 1n+f Con{FcWhs{Nil{}}, r}:
      fc.go(f, r, e)
    case 1n+f Con{FcWhs{Con{WhHot{d, w, loc}, wr}}, r}:
      fc.go(f, FcHot{d, Some{w}, True{}, loc} <> FcWhs{wr} <> r, e)
    case 1n+f Con{FcWhs{Con{WhCtr{d, c, xs}, wr}}, r}:
      fc.go(f, FcCtr{d, c, xs} <> FcWhs{wr} <> r, e)
    case 1n+f Con{FcHot{+def_k, +B, +force, +local}, r}:
      +hr = es.heat.ins(e, heat.key(def_k, force, local, B))
      fc.go(f, FcSeen{bes.z(hr), def_k, B, force, local} <> r, bes.es(hr))
    case 1n+f Con{FcSeen{True{}, def_k, B, force, local}, r}:
      fc.go(f, r, e)
    case 1n+f Con{FcSeen{False{}, def_k, B, force, local}, r}:
      +bk = es.bk(e)
      +w = Maybe.map(&2, H.H, H.H, t => Cb.ty.wnf(Cb.bk.w(bk), t), B)
      fc.go(f, FcHotW{def_k, w, force, local} <> r, e)
    case 1n+f Con{FcHotW{def_k, Some{H.HLam{k, i, cl, s, q}}, force, local}, r}:
      +body = W.apc(Cb.bk.real(es.bk(e)), cl, Cb.DUMMY())
      fc.go(f, FcHot{def_k, Some{body}, force, local} <> r, e)
    case 1n+f Con{FcHotW{+def_k, Some{H.HAdt{+ak, +xs, ar, as}}, +force, +local}, r}:
      +tail : List<&2, FcJ> = Bool.pick(List<&2, FcJ>, force, [FcAdtForce{def_k, ak, xs, local}], [FcWhen{"type", ak, WhHot{def_k, H.HAdt{ak, xs, ar, as}, local}}])
      fc.go(f, FcHotList{def_k, xs, force, local} <> List.append(&2, FcJ, tail, r), e)
    case 1n+f Con{FcHotW{def_k, w, False{}, local}, r}:
      fc.go(f, r, e)
    case 1n+f Con{FcHotW{def_k, None{}, True{}, local}, r}:
      fc.go(f, r, es.die(e, "a type the C facts cannot read (no type)"))
    case 1n+f Con{FcHotW{def_k, Some{+t}, True{}, local}, r}:
      fc.go(f, FcFamChk{fam.check(e, t), def_k, t, local} <> r, e)
    case 1n+f Con{FcFamChk{FamHit{rk, fam, all, e2}, +def_k, t, +local}, r}:
      fc.go(f, FcHotList{def_k, all, True{}, local} <> FcFamTry{def_k, rk, fam, local} <> r, e2)
    case 1n+f Con{FcFamChk{FamNo{e2}, def_k, t, local}, r}:
      +ho = hot.other(t, def_k, local, r, e2)
      fc.go(f, hoto.js(ho), hoto.es(ho))
    case 1n+f Con{FcHotList{def_k, Nil{}, force, local}, r}:
      fc.go(f, r, e)
    case 1n+f Con{FcHotList{+def_k, Con{x, xr}, +force, +local}, r}:
      fc.go(f, FcHot{def_k, Some{x}, force, local} <> FcHotList{def_k, xr, force, local} <> r, e)
    case 1n+f Con{FcFamTry{def_k, rk, fam, local}, r}:
      +fi = es.fact.ins(e, "fam " ++ rk)
      +more : List<&2, FcJ> = Bool.pick(List<&2, FcJ>, fins.added(fi), [FcWhs{fins.ws(fi)}, FcHot{def_k, Some{fam}, True{}, local}], Nil{})
      fc.go(f, List.append(&2, FcJ, more, r), fins.es(fi))
    case 1n+f Con{FcAdtForce{def_k, +ak, xs, local}, r}:
      +fi = es.fact.ins(e, "type " ++ ak)
      +e2 = fins.es(fi)
      +cs = Cb.td.crs(Cb.bk.td(es.bk(e2), ak))
      +more : List<&2, FcJ> = Bool.pick(List<&2, FcJ>, fins.added(fi), [FcWhs{fins.ws(fi)}, FcCtrs{def_k, cs, xs}], Nil{})
      fc.go(f, List.append(&2, FcJ, more, r), e2)
    case 1n+f Con{FcCtrs{def_k, Nil{}, xs}, r}:
      fc.go(f, r, e)
    case 1n+f Con{FcCtrs{+def_k, Con{+c, cr}, +xs}, r}:
      fc.go(f, FcAdd{"ctr", Cb.cr.k(c)} <> FcCtr{def_k, c, xs} <> FcCtrs{def_k, cr, xs} <> r, e)
    case 1n+f Con{FcCtr{def_k, c, xs}, r}:
      +ds = ctr.tail.xs(es.bk(e), c, xs)
      +loc = Bool.not(all.live(ds))
      fc.go(f, FcHotList{def_k, Cb.doms.live.As(ds), True{}, loc} <> r, e)

def fact.add(+e: Es, +kind: String, +k: String) -> BEs:
  +was = fact(e, kind, k)
  BEs{Bool.not(was), fc.go(4294967295n, [FcAdd{kind, k}], e)}

def fact.when(e: Es, kind: String, k: String, w: Wh) -> Es:
  fc.go(4294967295n, [FcWhen{kind, k, w}], e)

def facts.hot(e: Es, def_k: String, B: Maybe<&2, H.H>, force: Bool, local: Bool) -> Es:
  fc.go(4294967295n, [FcHot{def_k, B, force, local}], e)

def facts.ctr(e: Es, def_k: String, c: W.Cr, xs: List<&2, H.H>) -> Es:
  fc.go(4294967295n, [FcCtr{def_k, c, xs}], e)

# ANF (comp.ts L1867-1957)
# ------------------------

type Bind1 is Data:
  Bind1{p: H.H, v: H.H}

type Av is Data:
  Av{h: H.H, ch: Bool}

type CutR is Data:
  CutR{av: Av, bs: List<&2, Bind1>, es: Es}

def cutr.av(+c: CutR) -> Av:
  match c:
    case CutR{av, bs, es}:
      av

def cutr.bs(+c: CutR) -> List<&2, Bind1>:
  match c:
    case CutR{av, bs, es}:
      bs

def cutr.es(+c: CutR) -> Es:
  match c:
    case CutR{av, bs, es}:
      es

def anf.cut.flat(flat: Bool, r: H.H, rch: Bool, +T: Maybe<&2, H.H>, bs: List<&2, Bind1>, e: Es) -> CutR:
  match flat:
    case True{}:
      CutR{Av{r, rch}, bs, e}
    case False{}:
      +pr = es.probe("h", e)
      +p = hes.h(pr)
      +e2 = hes.es(pr)
      +ty = Cb.ty.or(T)
      CutR{Av{H.HAnn{p, ty, C.NoSp{}}, True{}}, Bind1{p, H.HAnn{r, ty, C.NoSp{}}} <> bs, e2}

def anf.cut.sp(ckk: Maybe<&2, String>, +r: H.H, rch: Bool, T: Maybe<&2, H.H>, bs: List<&2, Bind1>, e: Es) -> CutR:
  match ckk:
    case None{}:
      CutR{Av{r, rch}, bs, e}
    case Some{_}:
      +fc = flat.call(e, r)
      anf.cut.flat(bes.z(fc), r, rch, T, bs, bes.es(fc))

def anf.cut(+r: H.H, rch: Bool, T: Maybe<&2, H.H>, bs: List<&2, Bind1>, e: Es) -> CutR:
  +sr = es.spine(e, r)
  anf.cut.sp(Cb.sp.k(spes.sp(sr)), r, rch, T, bs, spes.es(sr))

def ctr.mask.go(xs: List<&2, H.H>, ds: List<&2, Cb.Dom>) -> List<&2, Bool>:
  match xs ds:
    case Nil{} _:
      Nil{}
    case Con{x, xr} Nil{}:
      True{} <> ctr.mask.go(xr, Nil{})
    case Con{x, xr} Con{d, dr}:
      Cb.dom.live(d) <> ctr.mask.go(xr, dr)

def cr.tail.or(+bk: Cb.Bk, m: Maybe<&2, W.Cr>) -> List<&2, Cb.Dom>:
  match m:
    case Some{c}:
      Cb.ctr.tail(bk, c)
    case None{}:
      Nil{}

def ctr.live.mask(+bk: Cb.Bk, +k: String, xs: List<&2, H.H>) -> List<&2, Bool>:
  ctr.mask.go(xs, cr.tail.or(bk, Cb.bk.cr(bk, k)))

def anf.wrap(bs: List<&2, Bind1>, b: H.H, e: Es) -> HEs:
  match bs:
    case Nil{}:
      HEs{b, False{}, e}
    case Con{Bind1{p, v}, r}:
      +lr = es.let.open(e, [p], [v], b, [C.QL{}])
      anf.wrap(r, hes.h(lr), hes.es(lr))

type Aj is Data:
  AjGo{u: H.H, top: Bool, T: Maybe<&2, H.H>}
  AjNode{const_z: Bool, s: H.H, top: Bool, T: Maybe<&2, H.H>}
  AjLamT{lam: H.H, lcl: H.Cl, to: Cb.To, top: Bool}
  AjAnn{orig: H.H, aT: H.H, sp: C.Sp}
  AjCtr{orig: H.H, k: String, sp: C.Sp, xs: List<&2, H.H>, live: List<&2, Bool>, acc: List<&2, H.H>, ch: Bool}
  AjCtr1{orig: H.H, k: String, sp: C.Sp, xr: List<&2, H.H>, lr: List<&2, Bool>, acc: List<&2, H.H>, ch: Bool}
  AjSpine{v: H.H, rev_live: List<&2, Bool>}
  AjSpNode{fn: H.H, rev_live: List<&2, Bool>}
  AjSpAnn{orig: H.H, aT: H.H, sp: C.Sp}
  AjSpApp1{orig: H.H, fx: H.H, sp: C.Sp, on: Bool, fT: Maybe<&2, H.H>}
  AjSpApp2{orig: H.H, g: H.H, gch: Bool, sp: C.Sp}
  AjSpDone{top: Bool, T: Maybe<&2, H.H>}
  AjLetVs{vs: List<&2, H.H>, ps: List<&2, H.H>, on: List<&2, Bool>, body: H.H, top: Bool, T: Maybe<&2, H.H>}
  AjLet1{p: H.H, vr: List<&2, H.H>, pr: List<&2, H.H>, or: List<&2, Bool>, body: H.H, top: Bool, T: Maybe<&2, H.H>}
  AjLamAnn{B: H.H}
  # the value on top replaced its node (comp.ts's go gave a new object: a
  # Let's or a Rwt's body), so it is a change even when it is unchanged
  AjChg{}

def av.top(vs: List<&2, Av>) -> Av:
  match vs:
    case Con{v, _}:
      v
    case Nil{}:
      Av{Cb.DUMMY(), False{}}

def av.h(+a: Av) -> H.H:
  match a:
    case Av{h, ch}:
      h

def av.ch(+a: Av) -> Bool:
  match a:
    case Av{h, ch}:
      ch

def rev.on(xs: List<&2, Bool>) -> Bool:
  match xs:
    case Con{on, lr}:
      on
    case Nil{}:
      True{}

def rev.lr(xs: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Con{on, lr}:
      lr
    case Nil{}:
      Nil{}

def anf.go(+fuel: Nat, js: List<&2, Aj>, +vs: List<&2, Av>, +bs: List<&2, Bind1>, +e: Es) -> CutR:
  match fuel js:
    case 0n _:
      CutR{av.top(vs), bs, e}
    case _ Nil{}:
      CutR{av.top(vs), bs, e}
    case 1n+f Con{AjGo{u, top, T}, r}:
      +s = Cb.cf.force(u)
      anf.go(f, AjNode{Cb.cf.const(s), s, top, T} <> r, vs, bs, e)
    case 1n+f Con{AjNode{True{}, s, top, T}, r}:
      anf.go(f, r, Av{s, False{}} <> vs, bs, e)
    case 1n+f Con{AjNode{False{}, H.HAnn{+x, +aT, +sp}, top, T}, r}:
      anf.go(f, AjGo{x, top, Some{aT}} <> AjAnn{H.HAnn{x, aT, sp}, aT, sp} <> r, vs, bs, e)
    case 1n+f Con{AjNode{False{}, H.HRwt{eq, pr, body, sp}, top, T}, r}:
      anf.go(f, AjGo{body, top, T} <> AjChg{} <> r, vs, bs, e)
    case 1n+f Con{AjNode{False{}, H.HCtr{+k, +xs, +sp}, top, T}, r}:
      +mask = ctr.live.mask(es.bk(e), k, xs)
      anf.go(f, AjCtr{H.HCtr{k, xs, sp}, k, sp, xs, mask, Nil{}, False{}} <> r, vs, bs, e)
    case 1n+f Con{AjNode{False{}, H.HRef{rk, rsp, rb}, top, T}, r}:
      +h : H.H = H.HRef{rk, rsp, rb}
      +sr = es.spine(e, h)
      anf.go(f, AjSpine{h, List.reverse(&2, Bool, Cb.sp.live(spes.sp(sr)))} <> AjSpDone{top, T} <> r, vs, bs, spes.es(sr))
    case 1n+f Con{AjNode{False{}, H.HApp{af, ax, asp}, top, T}, r}:
      +h : H.H = H.HApp{af, ax, asp}
      +sr = es.spine(e, h)
      anf.go(f, AjSpine{h, List.reverse(&2, Bool, Cb.sp.live(spes.sp(sr)))} <> AjSpDone{top, T} <> r, vs, bs, spes.es(sr))
    case 1n+f Con{AjNode{False{}, H.HLet{+lbs, lcl, lsp}, top, T}, r}:
      +lt : H.H = H.HLet{lbs, lcl, lsp}
      +ll = es.let.live(e, lt)
      +op = lles.op(ll)
      anf.go(f, AjLetVs{Cb.hb.vals(lbs), Cb.op.ps(op), lles.on(ll), Cb.op.b(op), top, T} <> AjChg{} <> r, vs, bs, lles.es(ll))
    case 1n+f Con{AjNode{False{}, H.HLam{lk, li, lcl, lsp, lq}, top, None{}}, r}:
      anf.go(f, r, Av{H.HLam{lk, li, lcl, lsp, lq}, False{}} <> vs, bs, e)
    case 1n+f Con{AjNode{False{}, H.HLam{lk, li, +lcl, lsp, lq}, top, Some{ty}}, r}:
      +lam : H.H = H.HLam{lk, li, lcl, lsp, lq}
      +to = Cb.tele.open(Cb.bk.w(es.bk(e)), ty)
      anf.go(f, AjLamT{lam, lcl, to, top} <> r, vs, bs, e)
    case 1n+f Con{AjNode{False{}, s, top, T}, r}:
      anf.go(f, r, Av{s, False{}} <> vs, bs, e)
    case 1n+f Con{AjLamT{lam, lcl, Cb.ToAll{C.QN{}, ak, aA, acl}, top}, r}:
      +real = Cb.bk.real(es.bk(e))
      +B = W.apc(real, acl, Cb.DUMMY())
      +body = W.apc(real, lcl, Cb.DUMMY())
      anf.go(f, AjGo{body, top, Some{B}} <> AjLamAnn{B} <> r, vs, bs, e)
    case 1n+f Con{AjLamT{lam, lcl, to, top}, r}:
      anf.go(f, r, Av{lam, False{}} <> vs, bs, e)
    case 1n+f Con{AjAnn{orig, aT, sp}, r}:
      match vs:
        case Con{Av{x, False{}}, vr}:
          anf.go(f, r, Av{orig, False{}} <> vr, bs, e)
        case Con{Av{x, True{}}, vr}:
          anf.go(f, r, Av{H.HAnn{x, aT, sp}, True{}} <> vr, bs, e)
        case Nil{}:
          anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjChg{}, r}:
      match vs:
        case Con{Av{x, ch}, vr}:
          anf.go(f, r, Av{x, True{}} <> vr, bs, e)
        case Nil{}:
          anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjLamAnn{B}, r}:
      match vs:
        case Con{Av{x, ch}, vr}:
          anf.go(f, r, Av{H.HAnn{x, B, C.NoSp{}}, True{}} <> vr, bs, e)
        case Nil{}:
          anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjCtr{orig, k, sp, Nil{}, live, acc, False{}}, r}:
      anf.go(f, r, Av{orig, False{}} <> vs, bs, e)
    case 1n+f Con{AjCtr{orig, k, sp, Nil{}, live, acc, True{}}, r}:
      anf.go(f, r, Av{H.HCtr{k, List.reverse(&2, H.H, acc), sp}, True{}} <> vs, bs, e)
    case 1n+f Con{AjCtr{orig, k, sp, Con{x, xr}, Con{True{}, lr}, acc, ch}, r}:
      anf.go(f, AjGo{x, False{}, None{}} <> AjCtr1{orig, k, sp, xr, lr, acc, ch} <> r, vs, bs, e)
    case 1n+f Con{AjCtr{orig, k, sp, Con{x, xr}, Con{False{}, lr}, acc, ch}, r}:
      anf.go(f, AjCtr{orig, k, sp, xr, lr, x <> acc, ch} <> r, vs, bs, e)
    case 1n+f Con{AjCtr{orig, k, sp, Con{x, xr}, Nil{}, acc, ch}, r}:
      anf.go(f, AjGo{x, False{}, None{}} <> AjCtr1{orig, k, sp, xr, Nil{}, acc, ch} <> r, vs, bs, e)
    case 1n+f Con{AjCtr1{orig, k, sp, xr, lr, acc, ch}, r}:
      match vs:
        case Con{Av{nx, xch}, vr}:
          anf.go(f, AjCtr{orig, k, sp, xr, lr, nx <> acc, Bool.or(ch, xch)} <> r, vr, bs, e)
        case Nil{}:
          anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjSpine{v, rev_live}, r}:
      anf.go(f, AjSpNode{Cb.cf.force(v), rev_live} <> r, vs, bs, e)
    case 1n+f Con{AjSpNode{H.HAnn{+x, +aT, +sp}, rev_live}, r}:
      anf.go(f, AjSpine{x, rev_live} <> AjSpAnn{H.HAnn{x, aT, sp}, aT, sp} <> r, vs, bs, e)
    case 1n+f Con{AjSpNode{H.HApp{+ff, +fx, +sp}, +rev_live}, r}:
      +orig : H.H = H.HApp{ff, fx, sp}
      anf.go(f, AjSpine{ff, rev.lr(rev_live)} <> AjSpApp1{orig, fx, sp, rev.on(rev_live), Cb.ty.ann(ff)} <> r, vs, bs, e)
    case 1n+f Con{AjSpNode{fn, rev_live}, r}:
      anf.go(f, r, Av{fn, False{}} <> vs, bs, e)
    case 1n+f Con{AjSpAnn{orig, aT, sp}, r}:
      match vs:
        case Con{Av{x, False{}}, vr}:
          anf.go(f, r, Av{orig, False{}} <> vr, bs, e)
        case Con{Av{x, True{}}, vr}:
          anf.go(f, r, Av{H.HAnn{x, aT, sp}, True{}} <> vr, bs, e)
        case Nil{}:
          anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjSpApp1{orig, fx, sp, False{}, fT}, r}:
      match vs:
        case Con{Av{g, False{}}, vr}:
          anf.go(f, r, Av{orig, False{}} <> vr, bs, e)
        case Con{Av{g, True{}}, vr}:
          anf.go(f, r, Av{H.HApp{g, fx, sp}, True{}} <> vr, bs, e)
        case Nil{}:
          anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjSpApp1{orig, fx, sp, True{}, fT}, r}:
      match vs:
        case Con{Av{g0, gch0}, vr}:
          +cr = anf.cut(g0, gch0, fT, bs, e)
          +gav = cutr.av(cr)
          anf.go(f, AjGo{fx, False{}, None{}} <> AjSpApp2{orig, av.h(gav), av.ch(gav), sp} <> r, vr, cutr.bs(cr), cutr.es(cr))
        case Nil{}:
          anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjSpApp2{+orig, g, +gch, sp}, r}:
      match vs:
        case Con{Av{nx, +xch}, vr}:
          +ch = Bool.or(gch, xch)
          +nh : H.H = Bool.pick(H.H, ch, H.HApp{g, nx, sp}, orig)
          anf.go(f, r, Av{nh, ch} <> vr, bs, e)
        case Nil{}:
          anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjSpDone{True{}, T}, r}:
      anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjSpDone{False{}, T}, r}:
      match vs:
        case Con{Av{s, sch}, vr}:
          +cr = anf.cut(s, sch, T, bs, e)
          anf.go(f, r, cutr.av(cr) <> vr, cutr.bs(cr), cutr.es(cr))
        case Nil{}:
          anf.go(f, r, vs, bs, e)
    case 1n+f Con{AjLetVs{Nil{}, ps, on, body, top, T}, r}:
      anf.go(f, AjGo{body, top, T} <> r, vs, bs, e)
    case 1n+f Con{AjLetVs{Con{v, vr}, Con{p, pr}, Con{True{}, or}, body, top, T}, r}:
      anf.go(f, AjGo{v, True{}, None{}} <> AjLet1{p, vr, pr, or, body, top, T} <> r, vs, bs, e)
    case 1n+f Con{AjLetVs{Con{v, vr}, Con{p, pr}, Con{False{}, or}, body, top, T}, r}:
      anf.go(f, AjLetVs{vr, pr, or, body, top, T} <> r, vs, bs, e)
    case 1n+f Con{AjLetVs{vs2, ps, on, body, top, T}, r}:
      anf.go(f, AjGo{body, top, T} <> r, vs, bs, e)
    case 1n+f Con{AjLet1{p, vr, pr, or, body, top, T}, r}:
      match vs:
        case Con{Av{nv, vch}, vrest}:
          anf.go(f, AjLetVs{vr, pr, or, body, top, T} <> r, vrest, Bind1{p, nv} <> bs, e)
        case Nil{}:
          anf.go(f, r, vs, bs, e)

def any.non.call.go(+fuel: Nat, hit: Bool, vs: List<&2, H.H>, e: Es) -> BEs:
  match fuel hit vs:
    case 0n _ _:
      BEs{False{}, e}
    case _ True{} _:
      BEs{True{}, e}
    case _ False{} Nil{}:
      BEs{False{}, e}
    case 1n+f False{} Con{v, r}:
      +sr = es.spine(e, v)
      any.non.call.go(f, Maybe.is_none(&2, String, Cb.sp.k(spes.sp(sr))), r, spes.es(sr))

def any.non.call(vs: List<&2, H.H>, e: Es) -> BEs:
  any.non.call.go(4294967295n, False{}, vs, e)

def let.chain(ps: List<&2, H.H>, vs: List<&2, H.H>, b: H.H, e: Es) -> HEs:
  match ps vs:
    case Nil{} _:
      HEs{b, False{}, e}
    case _ Nil{}:
      HEs{b, False{}, e}
    case Con{p, pr} Con{v, vr}:
      +inner = let.chain(pr, vr, b, e)
      es.let.open(hes.es(inner), [p], [v], hes.h(inner), [C.QL{}])

type LvR is Data:
  LvR{ws: List<&2, H.H>, ch: Bool, bs: List<&2, Bind1>, es: Es}

def anf.let.vs(+fuel: Nat, vs: List<&2, H.H>, ws: List<&2, H.H>, +ch: Bool, bs: List<&2, Bind1>, e: Es) -> LvR:
  match fuel vs:
    case 0n _:
      LvR{List.reverse(&2, H.H, ws), ch, bs, e}
    case _ Nil{}:
      LvR{List.reverse(&2, H.H, ws), ch, bs, e}
    case 1n+f Con{v, r}:
      +cr = anf.go(4294967295n, [AjGo{v, True{}, None{}}], Nil{}, bs, e)
      +av = cutr.av(cr)
      anf.let.vs(f, r, av.h(av) <> ws, Bool.or(ch, av.ch(av)), cutr.bs(cr), cutr.es(cr))

def all.true(xs: List<&2, Bool>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{True{}, r}:
      all.true(r)
    case Con{False{}, r}:
      False{}

def anf.let.fin(unchanged: Bool, bs: List<&2, Bind1>, +orig: H.H, +lt: H.H, +forced_ch: Bool, ps: List<&2, H.H>, ws: List<&2, H.H>, ob: H.H, e: Es) -> HEs:
  match unchanged bs:
    case True{} Nil{}:
      HEs{Bool.pick(H.H, forced_ch, lt, orig), forced_ch, e}
    case True{} bs2:
      +wr = anf.wrap(bs2, lt, e)
      HEs{hes.h(wr), True{}, hes.es(wr)}
    case False{} bs2:
      +lr = es.let.open(e, ps, ws, ob, Nil{})
      +wr = anf.wrap(bs2, hes.h(lr), hes.es(lr))
      HEs{hes.h(wr), True{}, hes.es(wr)}

def anf.let.done(lv: LvR, on: List<&2, Bool>, orig: H.H, lt: H.H, forced_ch: Bool, ps: List<&2, H.H>, ob: H.H) -> HEs:
  match lv:
    case LvR{ws, +wch, bs, e}:
      anf.let.fin(Bool.and(all.true(on), Bool.not(wch)), bs, orig, lt, forced_ch, ps, ws, ob, e)

def ann.if(ty: Maybe<&2, H.H>, b: H.H) -> H.H:
  match ty:
    case None{}:
      b
    case Some{T}:
      H.HAnn{b, T, C.NoSp{}}

def anf.nonlet.fin(cr: CutR, +orig: H.H, +forced_ch: Bool, ty: Maybe<&2, H.H>) -> HEs:
  match cr:
    case CutR{Av{b, +bch}, Nil{}, e}:
      +ch = Bool.or(bch, forced_ch)
      HEs{Bool.pick(H.H, ch, b, orig), ch, e}
    case CutR{Av{b, bch}, bs2, e}:
      +wr = anf.wrap(bs2, ann.if(ty, b), e)
      HEs{hes.h(wr), True{}, hes.es(wr)}

type AnfJ is Data:
  AnfTop{orig: H.H, x: H.H, forced_ch: Bool, ty: Maybe<&2, H.H>}
  AnfLetChk{empty: Bool, ge2: Bool, orig: H.H, lt: H.H, forced_ch: Bool, on: List<&2, Bool>, ps: List<&2, H.H>, vs: List<&2, H.H>, ob: H.H}
  AnfSplit{split: Bool, orig: H.H, lt: H.H, forced_ch: Bool, on: List<&2, Bool>, ps: List<&2, H.H>, vs: List<&2, H.H>, ob: H.H}

def anf.step(+fuel: Nat, j: AnfJ, +e: Es) -> HEs:
  match fuel j:
    case 0n AnfTop{orig, x, forced_ch, ty}:
      HEs{orig, False{}, e}
    case 0n AnfLetChk{empty, ge2, orig, lt, forced_ch, on, ps, vs, ob}:
      HEs{orig, False{}, e}
    case 0n AnfSplit{split, orig, lt, forced_ch, on, ps, vs, ob}:
      HEs{orig, False{}, e}
    case 1n+f AnfTop{orig, H.HLet{+lbs, lcl, lsp}, forced_ch, ty}:
      +lt : H.H = H.HLet{lbs, lcl, lsp}
      +ll = es.let.live(e, lt)
      +on = lles.on(ll)
      +op = lles.op(ll)
      +e2 = lles.es(ll)
      +ps = Cb.args.of(Cb.op.ps(op), on)
      +vs = Cb.args.of(Cb.hb.vals(lbs), on)
      +ob = Cb.op.b(op)
      +plen = List.length(&2, H.H, ps)
      anf.step(f, AnfLetChk{Nat.is_eq(plen, 0n), Nat.is_ge(plen, 2n), orig, lt, forced_ch, on, ps, vs, ob}, e2)
    case 1n+f AnfLetChk{True{}, ge2, orig, lt, forced_ch, on, ps, vs, ob}:
      HEs{ob, True{}, e}
    case 1n+f AnfLetChk{False{}, True{}, orig, lt, forced_ch, on, ps, +vs, ob}:
      +nc = any.non.call(vs, e)
      anf.step(f, AnfSplit{bes.z(nc), orig, lt, forced_ch, on, ps, vs, ob}, bes.es(nc))
    case 1n+f AnfLetChk{False{}, False{}, orig, lt, forced_ch, on, ps, vs, ob}:
      anf.step(f, AnfSplit{False{}, orig, lt, forced_ch, on, ps, vs, ob}, e)
    case 1n+f AnfTop{orig, x, forced_ch, +ty}:
      +cr = anf.go(4294967295n, [AjGo{x, True{}, ty}], Nil{}, Nil{}, e)
      anf.nonlet.fin(cr, orig, forced_ch, ty)
    case 1n+f AnfSplit{True{}, orig, lt, forced_ch, on, ps, vs, ob}:
      +ch = let.chain(ps, vs, ob, e)
      +x2 = Cb.cf.force(hes.h(ch))
      +r = anf.step(f, AnfTop{hes.h(ch), x2, Bool.not(String.eq(Cb.h.tag(hes.h(ch)), Cb.h.tag(x2))), None{}}, hes.es(ch))
      HEs{hes.h(r), True{}, hes.es(r)}
    case 1n+f AnfSplit{False{}, orig, lt, forced_ch, on, ps, vs, ob}:
      anf.let.done(anf.let.vs(4294967295n, vs, Nil{}, False{}, Nil{}, e), on, orig, lt, forced_ch, ps, ob)

def anf(+t: H.H, ty: Maybe<&2, H.H>, e: Es) -> HEs:
  +x = Cb.cf.force(t)
  anf.step(4294967295n, AnfTop{t, x, Bool.not(String.eq(Cb.h.tag(t), Cb.h.tag(x))), ty}, e)

# Matches: mat_arms, arm_self, mat_lits, mat_ctrs, lits_cond (comp.ts L861-1005)
# ------------------------------------------------------------------------------

type Ma is Data:
  Ma{k: String, h: H.H}

def mat.arm.k(+a: Ma) -> String:
  match a:
    case Ma{k, h}:
      k

def mat.arm.h(+a: Ma) -> H.H:
  match a:
    case Ma{k, h}:
      h

type Mas is Data:
  Mas{arms: List<&2, Ma>, end: H.H}

def mas.arms(+m: Mas) -> List<&2, Ma>:
  match m:
    case Mas{arms, end}:
      arms

def mas.end(+m: Mas) -> H.H:
  match m:
    case Mas{arms, end}:
      end

def mat.arms.go(fuel: Nat, stripped: H.H, end: H.H, acc: List<&2, Ma>) -> Mas:
  match fuel stripped:
    case 1n+f H.HMat{k, h, +m, s}:
      mat.arms.go(f, Cb.cf.strip(m), m, Ma{k, h} <> acc)
    case _ _:
      Mas{List.reverse(&2, Ma, acc), end}

def mat.arms(+t: H.H) -> Mas:
  mat.arms.go(4294967295n, Cb.cf.strip(t), t, Nil{})

def ma.find(xs: List<&2, Ma>, +k: String) -> Maybe<&2, H.H>:
  match xs:
    case Nil{}:
      None{}
    case Con{Ma{+ak, h}, r}:
      Bool.pick(Maybe<&2, H.H>, String.eq(ak, k), Some{h}, ma.find(r, k))

def ma.first(xs: List<&2, Ma>) -> Maybe<&2, H.H>:
  match xs:
    case Con{Ma{ak, ah}, ar}:
      Some{ah}
    case Nil{}:
      None{}

type Row is Data:
  Row{arm: H.H, bits: U32, val: U32, flds: U32}

def row.arm(+r: Row) -> H.H:
  match r:
    case Row{a, b, v, f}:
      a

type RowsEs is Data:
  RowsEs{rows: List<&2, Row>, es: Es}

def rses.rows(+r: RowsEs) -> List<&2, Row>:
  match r:
    case RowsEs{rows, es}:
      rows

def rses.es(+r: RowsEs) -> Es:
  match r:
    case RowsEs{rows, es}:
      es

type BkK is Data:
  BkWord{k: String, bits: U32, val: U32}
  BkNat{val: U32}

def back.word.go(fuel: Nat, done: Bool, +bits: U32, +val: U32, w: H.H) -> H.H:
  match fuel done:
    case 0n _:
      w
    case _ True{}:
      w
    case 1n+f False{}:
      +i = (bits - 1 : U32)
      +bit = U32.and(U32.shrn(val, U32.to_nat(i)), 1)
      +ck = Bool.pick(String, U32.is_eq(bit, 1), "True", "False")
      back.word.go(f, U32.is_eq(i, 0), i, val, H.HCtr{"WCon", [H.HCtr{ck, Nil{}, C.NoSp{}}, w], C.NoSp{}})

def back.nat.go(fuel: Nat, done: Bool, +n: U32, t: H.H) -> H.H:
  match fuel done:
    case 0n _:
      t
    case _ True{}:
      t
    case 1n+f False{}:
      +n2 = (n - 1 : U32)
      back.nat.go(f, U32.is_eq(n2, 0), n2, H.HCtr{"Succ", [t], C.NoSp{}})

def back.eval(+bk: BkK, ps: List<&2, H.H>) -> H.H:
  match bk ps:
    case BkWord{k, +bits, val} Con{p0, Con{p1, Nil{}}}:
      H.HCtr{k, [back.word.go(40n, U32.is_eq(bits, 0), bits, val, H.HCtr{"WCon", [p0, p1], C.NoSp{}})], C.NoSp{}}
    case BkWord{k, +bits, val} Con{p0, _}:
      H.HCtr{k, [back.word.go(40n, U32.is_eq(bits, 0), bits, val, p0)], C.NoSp{}}
    case BkNat{+val} Con{p0, _}:
      back.nat.go(4294967295n, U32.is_eq(val, 0), val, p0)
    case _ _:
      Cb.DUMMY()

type AsJ is Data:
  AsGo{t: H.H, top: Bool}
  AsNode{const_z: Bool, s: H.H, top: Bool}
  AsLam{orig: H.H, k: String, i: U32, sp: C.Sp, q: C.Q, ps0: List<&2, H.H>}
  AsLetVs{orig: H.H, lbs: List<&2, H.HB>, sp: C.Sp, ps0: List<&2, H.H>, vs: List<&2, H.H>}
  AsLet1{orig: H.H, lbs: List<&2, H.HB>, sp: C.Sp, ps0: List<&2, H.H>, b: H.H, bch: Bool, vr: List<&2, H.H>, acc: List<&2, H.H>, vch: Bool}
  AsAnn{orig: H.H, aT: H.H, sp: C.Sp}
  AsApp1{orig: H.H, x: H.H, sp: C.Sp}
  AsApp2{orig: H.H, g: H.H, gch: Bool, sp: C.Sp}
  AsCtr{orig: H.H, k: String, sp: C.Sp, xs: List<&2, H.H>, acc: List<&2, H.H>, ch: Bool}
  AsCtr1{orig: H.H, k: String, sp: C.Sp, xr: List<&2, H.H>, acc: List<&2, H.H>, ch: Bool}
  AsMat1{orig: H.H, k: String, m: H.H, sp: C.Sp}
  AsMat2{orig: H.H, k: String, nh: H.H, hch: Bool, sp: C.Sp}
  AsRwt{orig: H.H, eq: H.H, pr: H.H, sp: C.Sp}

type AsR is Data:
  AsR{av: Av, ps: List<&2, H.H>, es: Es}

def ps.push.hd(hd: Bool, ops: List<&2, H.H>, ps: List<&2, H.H>) -> List<&2, H.H>:
  match hd ops:
    case True{} Con{p0, _}:
      p0 <> ps
    case _ _:
      ps

def ctr.is.back(+bk: Cb.Bk, +cs: H.H, +bkk: BkK, ps: List<&2, H.H>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case ps_non:
      Cb.term.same(bk, cs, back.eval(bkk, List.reverse(&2, H.H, ps_non)))

def rebind.lam.es(lk: String, li: U32, lsp: C.Sp, lq: C.Q, ps0: List<&2, H.H>, nb: H.H, +e: Es) -> HEs:
  es.let.open.at(Cb.rebind.lam(lk, li, lsp, lq, ps0, nb, es.st(e)), e)

def rebind.let.es(lbs: List<&2, H.HB>, vs: List<&2, H.H>, lsp: C.Sp, ps0: List<&2, H.H>, nb: H.H, +e: Es) -> HEs:
  es.let.open.at(Cb.rebind.let(lbs, vs, lsp, ps0, nb, es.st(e)), e)

def as.let1.fin(ch: Bool, orig: H.H, lbs: List<&2, H.HB>, vs: List<&2, H.H>, lsp: C.Sp, ps0: List<&2, H.H>, b: H.H, e: Es) -> HEs:
  match ch:
    case False{}:
      HEs{orig, False{}, e}
    case True{}:
      rebind.let.es(lbs, vs, lsp, ps0, b, e)

def as.go(+fuel: Nat, +n: U32, +self: H.H, +bkk: BkK, js: List<&2, AsJ>, +vs: List<&2, Av>, +ps: List<&2, H.H>, +e: Es) -> AsR:
  match fuel js:
    case 0n _:
      AsR{av.top(vs), List.reverse(&2, H.H, ps), e}
    case _ Nil{}:
      AsR{av.top(vs), List.reverse(&2, H.H, ps), e}
    case 1n+f Con{AsGo{t, top}, r}:
      +s = H.h.force(t)
      as.go(f, n, self, bkk, AsNode{Cb.cf.const(s), s, top} <> r, vs, ps, e)
    case 1n+f Con{AsNode{True{}, s, top}, r}:
      as.go(f, n, self, bkk, r, Av{s, False{}} <> vs, ps, e)
    case 1n+f Con{AsNode{False{}, H.HCtr{+ck, +cxs, +csp}, top}, r}:
      +cs : H.H = H.HCtr{ck, cxs, csp}
      +hit = ctr.is.back(es.bk(e), cs, bkk, ps)
      +more : List<&2, AsJ> = Bool.pick(List<&2, AsJ>, hit, Nil{}, [AsCtr{cs, ck, csp, cxs, Nil{}, False{}}])
      +vs2 : List<&2, Av> = Bool.pick(List<&2, Av>, hit, Av{self, True{}} <> vs, vs)
      as.go(f, n, self, bkk, List.append(&2, AsJ, more, r), vs2, ps, e)
    case 1n+f Con{AsNode{False{}, H.HLam{+lk, +li, lcl, +lsp, +lq}, +top}, r}:
      +lam : H.H = H.HLam{lk, li, lcl, lsp, lq}
      +hd = Bool.and(top, Nat.is_lt(List.length(&2, H.H, ps), U32.to_nat(n)))
      +or = es.open(e, lam)
      +op = opes.op(or)
      +ps2 = ps.push.hd(hd, Cb.op.ps(op), ps)
      as.go(f, n, self, bkk, AsGo{Cb.op.b(op), hd} <> AsLam{lam, lk, li, lsp, lq, Cb.op.ps(op)} <> r, vs, ps2, opes.es(or))
    case 1n+f Con{AsNode{False{}, H.HLet{+lbs, lcl, +lsp}, top}, r}:
      +lt : H.H = H.HLet{lbs, lcl, lsp}
      +or = es.open(e, lt)
      +op = opes.op(or)
      as.go(f, n, self, bkk, AsGo{Cb.op.b(op), False{}} <> AsLetVs{lt, lbs, lsp, Cb.op.ps(op), Cb.hb.vals(lbs)} <> r, vs, ps, opes.es(or))
    case 1n+f Con{AsNode{False{}, H.HAnn{+ax, +aT, +asp}, top}, r}:
      as.go(f, n, self, bkk, AsGo{ax, top} <> AsAnn{H.HAnn{ax, aT, asp}, aT, asp} <> r, vs, ps, e)
    case 1n+f Con{AsNode{False{}, H.HApp{+af, +ax, +asp}, top}, r}:
      as.go(f, n, self, bkk, AsGo{af, False{}} <> AsApp1{H.HApp{af, ax, asp}, ax, asp} <> r, vs, ps, e)
    case 1n+f Con{AsNode{False{}, H.HMat{+mk, +mh, +mm, +msp}, top}, r}:
      as.go(f, n, self, bkk, AsGo{mh, False{}} <> AsMat1{H.HMat{mk, mh, mm, msp}, mk, mm, msp} <> r, vs, ps, e)
    case 1n+f Con{AsNode{False{}, H.HRwt{+re, +rp, +rf, +rsp}, top}, r}:
      as.go(f, n, self, bkk, AsGo{rf, False{}} <> AsRwt{H.HRwt{re, rp, rf, rsp}, re, rp, rsp} <> r, vs, ps, e)
    case 1n+f Con{AsNode{False{}, s2, top}, r}:
      as.go(f, n, self, bkk, r, Av{s2, False{}} <> vs, ps, e)
    case 1n+f Con{AsLam{orig, lk, li, lsp, lq, ps0}, r}:
      match vs:
        case Con{Av{nb, False{}}, vr}:
          as.go(f, n, self, bkk, r, Av{orig, False{}} <> vr, ps, e)
        case Con{Av{nb, True{}}, vr}:
          +rb = rebind.lam.es(lk, li, lsp, lq, ps0, nb, e)
          as.go(f, n, self, bkk, r, Av{hes.h(rb), True{}} <> vr, ps, hes.es(rb))
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsLetVs{orig, lbs, lsp, ps0, Nil{}}, r}:
      match vs:
        case Con{Av{nb, False{}}, vr}:
          as.go(f, n, self, bkk, r, Av{orig, False{}} <> vr, ps, e)
        case Con{Av{nb, True{}}, vr}:
          +rb = rebind.let.es(lbs, Nil{}, lsp, ps0, nb, e)
          as.go(f, n, self, bkk, r, Av{hes.h(rb), True{}} <> vr, ps, hes.es(rb))
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsLetVs{orig, lbs, lsp, ps0, Con{v1, vrest}}, r}:
      match vs:
        case Con{Av{nb, nbch}, vr}:
          as.go(f, n, self, bkk, AsGo{v1, False{}} <> AsLet1{orig, lbs, lsp, ps0, nb, nbch, vrest, Nil{}, False{}} <> r, vr, ps, e)
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsLet1{orig, lbs, lsp, ps0, b, +bch, Nil{}, acc, +vch}, r}:
      match vs:
        case Con{Av{nv, +nvch}, vr}:
          +ch = Bool.or(bch, Bool.or(vch, nvch))
          +rb = as.let1.fin(ch, orig, lbs, List.reverse(&2, H.H, nv <> acc), lsp, ps0, b, e)
          as.go(f, n, self, bkk, r, Av{hes.h(rb), ch} <> vr, ps, hes.es(rb))
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsLet1{orig, lbs, lsp, ps0, b, bch, Con{vnext, vrest}, acc, vch}, r}:
      match vs:
        case Con{Av{nv, nvch}, vr}:
          as.go(f, n, self, bkk, AsGo{vnext, False{}} <> AsLet1{orig, lbs, lsp, ps0, b, bch, vrest, nv <> acc, Bool.or(vch, nvch)} <> r, vr, ps, e)
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsAnn{orig, aT, sp}, r}:
      match vs:
        case Con{Av{nx, False{}}, vr}:
          as.go(f, n, self, bkk, r, Av{orig, False{}} <> vr, ps, e)
        case Con{Av{nx, True{}}, vr}:
          as.go(f, n, self, bkk, r, Av{H.HAnn{nx, aT, sp}, True{}} <> vr, ps, e)
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsApp1{orig, x, sp}, r}:
      match vs:
        case Con{Av{ng, gch}, vr}:
          as.go(f, n, self, bkk, AsGo{x, False{}} <> AsApp2{orig, ng, gch, sp} <> r, vr, ps, e)
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsApp2{+orig, ng, +gch, sp}, r}:
      match vs:
        case Con{Av{nx, +xch}, vr}:
          +ch = Bool.or(gch, xch)
          +nh : H.H = Bool.pick(H.H, ch, H.HApp{ng, nx, sp}, orig)
          as.go(f, n, self, bkk, r, Av{nh, ch} <> vr, ps, e)
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsCtr{orig, k, sp, Nil{}, acc, False{}}, r}:
      as.go(f, n, self, bkk, r, Av{orig, False{}} <> vs, ps, e)
    case 1n+f Con{AsCtr{orig, k, sp, Nil{}, acc, True{}}, r}:
      as.go(f, n, self, bkk, r, Av{H.HCtr{k, List.reverse(&2, H.H, acc), sp}, True{}} <> vs, ps, e)
    case 1n+f Con{AsCtr{orig, k, sp, Con{x, xr}, acc, ch}, r}:
      as.go(f, n, self, bkk, AsGo{x, False{}} <> AsCtr1{orig, k, sp, xr, acc, ch} <> r, vs, ps, e)
    case 1n+f Con{AsCtr1{orig, k, sp, xr, acc, ch}, r}:
      match vs:
        case Con{Av{nx, xch}, vr}:
          as.go(f, n, self, bkk, AsCtr{orig, k, sp, xr, nx <> acc, Bool.or(ch, xch)} <> r, vr, ps, e)
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsMat1{orig, k, m, sp}, r}:
      match vs:
        case Con{Av{nh, hch}, vr}:
          as.go(f, n, self, bkk, AsGo{m, False{}} <> AsMat2{orig, k, nh, hch, sp} <> r, vr, ps, e)
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsMat2{+orig, k, nh, +hch, sp}, r}:
      match vs:
        case Con{Av{nm, +mch}, vr}:
          +ch = Bool.or(hch, mch)
          +nm2 : H.H = Bool.pick(H.H, ch, H.HMat{k, nh, nm, sp}, orig)
          as.go(f, n, self, bkk, r, Av{nm2, ch} <> vr, ps, e)
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)
    case 1n+f Con{AsRwt{orig, eq, pr, sp}, r}:
      match vs:
        case Con{Av{nf, False{}}, vr}:
          as.go(f, n, self, bkk, r, Av{orig, False{}} <> vr, ps, e)
        case Con{Av{nf, True{}}, vr}:
          as.go(f, n, self, bkk, r, Av{H.HRwt{eq, pr, nf, sp}, True{}} <> vr, ps, e)
        case Nil{}:
          as.go(f, n, self, bkk, r, vs, ps, e)

def peel.open.lams(ps: List<&2, H.H>, t: H.H, e: Es) -> HEs:
  match ps:
    case Nil{}:
      HEs{t, False{}, e}
    case Con{p, r}:
      +or = es.open(e, H.h.strip(t))
      peel.open.lams(r, Cb.op.b(opes.op(or)), opes.es(or))

def any.ps.used.go(+fuel: Nat, hit: Bool, ps: List<&2, H.H>, +b: H.H, e: Es) -> BEs:
  match fuel hit ps:
    case 0n _ _:
      BEs{False{}, e}
    case _ True{} _:
      BEs{True{}, e}
    case _ False{} Nil{}:
      BEs{False{}, e}
    case 1n+f False{} Con{p, r}:
      +ur = es.uses(e, [b], Cb.var.i(p))
      any.ps.used.go(f, U32.is_gt(ues.u(ur), 0), r, b, ues.es(ur))

type ArmR is Data:
  ArmR{arm: H.H, flds: U32, es: Es}

def armr.arm(+a: ArmR) -> H.H:
  match a:
    case ArmR{arm, flds, es}:
      arm

def armr.flds(+a: ArmR) -> U32:
  match a:
    case ArmR{arm, flds, es}:
      flds

def armr.es(+a: ArmR) -> Es:
  match a:
    case ArmR{arm, flds, es}:
      es

def arm.self.short(short: Bool, ps: List<&2, H.H>, +out: H.H, +b: H.H, +n: U32, e: Es) -> ArmR:
  match short:
    case True{}:
      ArmR{out, n, e}
    case False{}:
      +ur = any.ps.used.go(4294967295n, False{}, ps, b, e)
      +keep = bes.z(ur)
      ArmR{Bool.pick(H.H, keep, out, b), Bool.pick(U32, keep, n, 0), bes.es(ur)}

def arm.self.fin(asr: AsR, +n: U32) -> ArmR:
  match asr:
    case AsR{Av{+out, ch}, +ps, e}:
      +pr = peel.open.lams(ps, out, e)
      arm.self.short(Nat.is_lt(List.length(&2, H.H, ps), U32.to_nat(n)), ps, out, hes.h(pr), n, hes.es(pr))

def arm.self(arm: H.H, +n: U32, self: H.H, bkk: BkK, e: Es) -> ArmR:
  arm.self.fin(as.go(4294967295n, n, self, bkk, [AsGo{arm, True{}}], Nil{}, Nil{}, e), n)

type Cov is Data:
  CovNo{}
  CovOn{has_h: Bool, end: H.H, cs: List<&2, String>}

def cov.wrap(cs: List<&2, String>, v: H.H) -> H.H:
  match cs:
    case Nil{}:
      v
    case Con{c, r}:
      cov.wrap(r, H.HCtr{"WCon", [H.HCtr{c, Nil{}, C.NoSp{}}, v], C.NoSp{}})

def inst.args(has_h: Bool, w: H.H) -> List<&2, H.H>:
  match has_h w:
    case True{} H.HCtr{k, xs, s}:
      xs
    case _ w2:
      [w2]

def inst.eval(+real: Map<&2, W.Td>, +has_h: Bool, end: H.H, w: H.H) -> H.H:
  term.apply.all(real, inst.args(has_h, w), end)

def cov.eval(+real: Map<&2, W.Td>, cov: Cov, v: H.H) -> H.H:
  match cov:
    case CovNo{}:
      Cb.DUMMY()
    case CovOn{has_h, end, cs}:
      inst.eval(real, has_h, end, cov.wrap(cs, v))

def cov.push(cov: Cov, c: String) -> Cov:
  match cov:
    case CovNo{}:
      CovNo{}
    case CovOn{has_h, end, cs}:
      CovOn{has_h, end, c <> cs}

type MlJ is Data:
  MlWalk{t: H.H, bits: U32, val: U32, cov: Cov}
  MlStep{h_opt: Maybe<&2, H.H>, b32: Bool, t: H.H, bits: U32, val: U32, cov: Cov}
  MlCov{lt2: Bool, cov: Cov, arms: List<&2, Ma>, end: H.H, has_h: Bool, bits: U32, val: U32}
  MlArms{arms: List<&2, Ma>, bits: U32, val: U32, sub: Cov}
  MlOwn{end: H.H, has_h: Bool, bits: U32, val: U32}

def ml.go(+fuel: Nat, +k: String, +self: H.H, js: List<&2, MlJ>, +ws: List<&2, Row>, +e: Es) -> RowsEs:
  match fuel js:
    case 0n _:
      RowsEs{List.reverse(&2, Row, ws), e}
    case _ Nil{}:
      RowsEs{List.reverse(&2, Row, ws), e}
    case 1n+f Con{MlWalk{+t, +bits, val, cov}, r}:
      +h_opt = ma.first(mas.arms(mat.arms(t)))
      ml.go(f, k, self, MlStep{h_opt, U32.is_eq(bits, 32), t, bits, val, cov} <> r, ws, e)
    case 1n+f Con{MlStep{Some{h}, True{}, t, bits, val, cov}, r}:
      ml.go(f, k, self, r, Row{h, 32, val, 0} <> ws, e)
    case 1n+f Con{MlStep{+h_opt, b32, t, bits, val, cov}, r}:
      +has_h = Maybe.is_some(&2, H.H, h_opt)
      +ms = mat.arms(Maybe.default(&2, H.H, h_opt, t))
      +arms = mas.arms(ms)
      +end = mas.end(ms)
      ml.go(f, k, self, MlCov{Nat.is_lt(List.length(&2, Ma, arms), 2n), cov, arms, end, has_h, bits, val} <> r, ws, e)
    case 1n+f Con{MlCov{False{}, cov, arms, end, has_h, bits, val}, r}:
      ml.go(f, k, self, MlArms{arms, bits, val, cov} <> r, ws, e)
    case 1n+f Con{MlCov{True{}, CovNo{}, arms, +end, +has_h, +bits, +val}, r}:
      +sub : Cov = CovOn{has_h, end, Nil{}}
      ml.go(f, k, self, MlArms{arms, bits, val, sub} <> MlOwn{end, has_h, bits, val} <> r, ws, e)
    case 1n+f Con{MlCov{True{}, CovOn{+ch_h, +cend, +ccs}, arms, +end, +has_h, +bits, +val}, r}:
      +pb = es.probe("b", e)
      +pt = es.probe("t", hes.es(pb))
      +e2 = hes.es(pt)
      +w : H.H = H.HCtr{"WCon", [hes.h(pb), hes.h(pt)], C.NoSp{}}
      +real = Cb.bk.real(es.bk(e2))
      +old_c : Cov = CovOn{ch_h, cend, ccs}
      +new_c : Cov = CovOn{has_h, end, Nil{}}
      +same = Cb.term.same(es.bk(e2), cov.eval(real, old_c, w), inst.eval(real, has_h, end, w))
      +sub = Bool.pick(Cov, same, old_c, new_c)
      +own_j : List<&2, MlJ> = Bool.pick(List<&2, MlJ>, same, Nil{}, [MlOwn{end, has_h, bits, val}])
      ml.go(f, k, self, MlArms{arms, bits, val, sub} <> List.append(&2, MlJ, own_j, r), ws, e2)
    case 1n+f Con{MlArms{Nil{}, bits, val, sub}, r}:
      ml.go(f, k, self, r, ws, e)
    case 1n+f Con{MlArms{Con{Ma{+c, a}, ar}, +bits, +val, +sub}, r}:
      +add = Bool.pick(U32, String.eq(c, "True"), U32.shln(1, U32.to_nat(bits)), 0)
      ml.go(f, k, self, MlWalk{a, (bits + 1 : U32), (val + add : U32), cov.push(sub, c)} <> MlArms{ar, bits, val, sub} <> r, ws, e)
    case 1n+f Con{MlOwn{end, has_h, +bits, +val}, r}:
      +ar = arm.self(end, Bool.pick(U32, has_h, 2, 1), self, BkWord{k, bits, val}, e)
      ml.go(f, k, self, r, Row{armr.arm(ar), bits, val, armr.flds(ar)} <> ws, armr.es(ar))

def mat.lits.at(first: Maybe<&2, H.H>, k: String, self: H.H, e: Es) -> RowsEs:
  match first:
    case Some{ah}:
      ml.go(4294967295n, k, self, [MlWalk{ah, 0, 0, CovNo{}}], Nil{}, e)
    case None{}:
      RowsEs{Nil{}, e}

def mat.lits(x: H.H, k: String, self: H.H, e: Es) -> RowsEs:
  mat.lits.at(ma.first(mas.arms(mat.arms(x))), k, self, e)

def is.hmat(t: H.H) -> Bool:
  match t:
    case H.HMat{mk, mh, mm, ms}:
      True{}
    case _:
      False{}

type RowEs is Data:
  RowEs{row: Row, es: Es}

def rowes.row(+r: RowEs) -> Row:
  match r:
    case RowEs{row, es}:
      row

def rowes.es(+r: RowEs) -> Es:
  match r:
    case RowEs{row, es}:
      es

def nat.row0.clean(z_opt: Maybe<&2, H.H>, end: H.H, +n: U32, self: H.H, e: Es) -> RowEs:
  match z_opt:
    case Some{zh}:
      RowEs{Row{zh, 64, n, 0}, e}
    case None{}:
      +ar = arm.self(end, 1, self, BkNat{n}, e)
      RowEs{Row{armr.arm(ar), 64, n, armr.flds(ar)}, armr.es(ar)}

def mat.nat.step(+fuel: Nat, cont: Bool, m2: H.H, tgt: H.H, +n: U32, +nv: U32, +self: H.H, +row0: Row, +acc: List<&2, Row>, +e: Es) -> RowsEs:
  match fuel cont:
    case 0n _:
      RowsEs{List.reverse(&2, Row, row0 <> acc), e}
    case 1n+f True{}:
      +ms = mat.arms(m2)
      +arms = mas.arms(ms)
      +end = mas.end(ms)
      +z_opt = ma.find(arms, "Zero")
      +s_opt = ma.find(arms, "Succ")
      +re = nat.row0.clean(z_opt, end, (n + 1 : U32), self, e)
      +tgt2 = Maybe.default(&2, H.H, s_opt, end)
      +m3 = Cb.cf.strip(tgt2)
      +has_s = Maybe.is_some(&2, H.H, s_opt)
      +n2 = (n + 1 : U32)
      +nv2 = Bool.pick(U32, has_s, (n2 + 1 : U32), n2)
      mat.nat.step(f, Bool.and(has_s, is.hmat(m3)), m3, tgt2, n2, nv2, self, rowes.row(re), row0 <> acc, rowes.es(re))
    case 1n+f False{}:
      +ar = arm.self(tgt, 1, self, BkNat{nv}, e)
      RowsEs{List.reverse(&2, Row, Row{armr.arm(ar), 0, nv, armr.flds(ar)} <> row0 <> acc), armr.es(ar)}

def mat.nat(x: H.H, +self: H.H, e: Es) -> RowsEs:
  +ms = mat.arms(x)
  +arms = mas.arms(ms)
  +end = mas.end(ms)
  +z_opt = ma.find(arms, "Zero")
  +s_opt = ma.find(arms, "Succ")
  +re = nat.row0.clean(z_opt, end, 0, self, e)
  +tgt = Maybe.default(&2, H.H, s_opt, end)
  +m2 = Cb.cf.strip(tgt)
  +has_s = Maybe.is_some(&2, H.H, s_opt)
  +nv = Bool.pick(U32, has_s, 1, 0)
  mat.nat.step(4294967295n, Bool.and(has_s, is.hmat(m2)), m2, tgt, 0, nv, self, rowes.row(re), Nil{}, rowes.es(re))

def lits.cond(+w: String, +bits: U32, +val: U32) -> String:
  +ge = U32.is_ge(bits, 32)
  +mask = (U32.shln(1, U32.to_nat(bits)) - 1 : U32)
  Bool.pick(String, ge, w ++ " == " ++ U32.show(val), "(" ++ w ++ " & " ++ U32.show(mask) ++ ") == " ++ U32.show(val))

def is.efq.at(s: H.H) -> Bool:
  match s:
    case H.HEfq{sp}:
      True{}
    case _:
      False{}

def is.efq(t: H.H) -> Bool:
  is.efq.at(Cb.cf.strip(t))

def mat.ctrs(+bk: Cb.Bk, x: H.H, +adt_k: String) -> List<&2, Ma>:
  +ms = mat.arms(x)
  +arms = mas.arms(ms)
  +end = mas.end(ms)
  +io = String.eq(adt_k, "IO.OP")
  +io_wild = Bool.and(io, Bool.not(is.efq(end)))
  +nc = List.length(&2, W.Cr, Cb.td.crs(Cb.bk.td(bk, adt_k)))
  +need_def = Bool.or(io, Nat.is_lt(List.length(&2, Ma, arms), nc))
  Bool.pick(List<&2, Ma>, io_wild, List.append(&2, Ma, arms, [Ma{"_", end}, Ma{"", H.HEfq{C.NoSp{}}}]),
    Bool.pick(List<&2, Ma>, need_def, List.append(&2, Ma, arms, [Ma{"", end}]), arms))

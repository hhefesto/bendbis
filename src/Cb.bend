import Base
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Show.bend as S
import ./Text.bend as T
import ./Check.bend as K

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Cb: comp.ts's lower layers (DESIGN.md, "Milestone 5", layers 1, 3, 4 and
# 5's file_book): the book the compiler reads, types and telescopes, the
# probes binders are opened with, terms (force, spine, kids, uses), defs
# (fun_of, def_raise) and file_book's walk, which picks what the program
# needs (FL.srcs) and how. Each answer is comp.ts's, in comp.ts's order:
# a binder is opened once per file (FL.opens), its probes numbered as
# PROBES, so what reads a probe's number answers as upstream.

# The book
# --------

# a foreign def's C source (effect_src's): the file its first .c import
# names (resolved from the declaring file's directory), the namespace it is
# declared in, and the file's bytes (None if unreadable); Comp.emit.io
# reads them before the pure compile
type Ef is Data:
  Ef{path: String, m: String, src: Maybe<&2, List<&2, U32>>}

# the book (its evaluator's view), its constructors, and the names comp.ts's
# OPERATIONS table answers in C (intr_of)
type Bk is Data:
  Bk{w: W.W, ct: Map<&2, W.Cr>, ops: Map<&2, Bool>, ef: Map<&2, Ef>}

def bk.w(+b: Bk) -> W.W:
  match b:
    case Bk{w, ct, ops, ef}:
      w

def bk.real(+b: Bk) -> Map<&2, W.Td>:
  W.w.real(bk.w(b))

def bk.td(+b: Bk, +k: String) -> W.Td:
  W.td.get(bk.real(b), k)

def bk.cr(+b: Bk, +k: String) -> Maybe<&2, W.Cr>:
  match b:
    case Bk{w, ct, ops, ef}:
      C.mp.find(W.Cr, ct, k)

def bk.is_ctr(+b: Bk, +k: String) -> Bool:
  Maybe.is_some(&2, W.Cr, bk.cr(b, k))

def bk.ef(+b: Bk, +k: String) -> Maybe<&2, Ef>:
  match b:
    case Bk{w, ct, ops, ef}:
      C.mp.find(Ef, ef, k)

def bk.is_op(+b: Bk, +k: String) -> Bool:
  match b:
    case Bk{w, ct, ops, ef}:
      C.mp.has(Bool, ops, k)

# OPERATIONS's names with a C intrinsic (comp.ts L139-245)
def OPS() -> List<&2, String>:
  ["U32.add", "U32.sub", "U32.and", "U32.or", "U32.xor", "U32.is_eq", "U32.is_ne", "U32.is_lt", "U32.is_le", "U32.is_gt", "U32.is_ge", "U32.mul", "U32.pow", "U32.log2", "U32.popcount", "Map.msb.u", "Map.bit", "U32.div", "U32.mod", "U32.inc", "U32.shl", "U32.shr", "U32.shln", "U32.shrn", "U32.not", "U32.is_zero", "U32.cmp", "U32.to_f32", "F32.from_nat", "U32.to_nat", "U32.from_nat", "F32.add", "F32.sub", "F32.mul", "F32.div", "F32.neg", "F32.is_eq", "F32.is_ne", "F32.is_lt", "F32.is_le", "F32.is_gt", "F32.is_ge", "F32.sqrt", "F32.exp", "F32.log", "F32.log2", "F32.log10", "F32.sin", "F32.cos", "F32.tan", "F32.asin", "F32.acos", "F32.atan", "F32.sinh", "F32.cosh", "F32.tanh", "F32.floor", "F32.ceil", "F32.trunc", "F32.abs", "F32.atan2", "F32.pow", "F32.mod", "F32.to_u32", "F32.bits", "F32.show", "F32.read", "Nat.add", "Nat.double", "Nat.mul", "Nat.cmp", "Nat.sub", "Nat.is_lt", "Nat.min", "Nat.max", "Nat.divmod", "Bool.or", "Bool.xor", "Array.new", "Array.set", "Array.get", "Array.get_unchecked", "Array.swap", "Array.size", "Array.clone", "Array.atomic.add", "Array.atomic.min", "Array.atomic.max", "Array.atomic.and", "Array.atomic.or", "Array.atomic.xor", "Array.atomic.exch", "Array.atomic.cas", "Array.atomic.fadd"]

def set.of(ks: List<&2, String>, m: Map<&2, Bool>) -> Map<&2, Bool>:
  match ks:
    case Nil{}:
      m
    case Con{k, r}:
      set.of(r, Map.set(&2, Bool, m, k, True{}))

def bk.new(w: W.W, ct: Map<&2, W.Cr>, ef: Map<&2, Ef>) -> Bk:
  Bk{w, ct, set.of(OPS(), Map.new(&2, Bool)), ef}

# An entry: def_foreign, done_live (a def with a body), fun_runs
def td.foreign(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      ffi
    case _:
      False{}

def td.done(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, Some{v}, b, u, ffi, l, rs}:
      True{}
    case _:
      False{}

def td.runs(+t: W.Td) -> Bool:
  Bool.or(td.done(t), td.foreign(t))

def td.base(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      b
    case W.TdAdt{n, g, T, c, b}:
      b
    case W.TdNo{}:
      False{}

def td.has(t: W.Td) -> Bool:
  match t:
    case W.TdNo{}:
      False{}
    case _:
      True{}

def td.is.def(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      True{}
    case _:
      False{}

# intr_of(k) !== undefined: a Base def, not foreign, with a C intrinsic
def intr.of(+bk: Bk, +k: String) -> Bool:
  +t = bk.td(bk, k)
  Bool.and(Bool.and(td.base(t), Bool.not(td.foreign(t))), Bool.and(bk.is_op(bk, k), td.is.def(t)))

# x kept in front of r, or dropped
def keep.if(z: Bool, x: H.H, r: List<&2, H.H>) -> List<&2, H.H>:
  match z:
    case True{}:
      x <> r
    case False{}:
      r

# DUMMY, PROBES[0]
def DUMMY() -> H.H:
  H.HVar{"~", 0, C.NoSp{}}

# Types
# -----

# ty_wnf: term_wnf, and a rewrite's body
def ty.wnf.go(fuel: Nat, +w: W.W, t: H.H) -> H.H:
  match fuel t:
    case 0n t:
      t
    case 1n+f H.HRwt{e, p, b, s}:
      ty.wnf.go(f, w, W.wnf(w, b))
    case 1n+f t:
      t

def ty.wnf(+w: W.W, t: H.H) -> H.H:
  ty.wnf.go(4294967295n, w, W.wnf(w, t))

# a telescope's next binder: tele_open
type To is Data:
  ToAll{q: C.Q, k: String, A: H.H, cl: H.Cl}
  ToEnd{ret: H.H}

def tele.open.at(r: H.H) -> To:
  match r:
    case H.HAll{q, k, i, A, cl, s}:
      ToAll{q, k, A, cl}
    case r:
      ToEnd{r}

def tele.open(+w: W.W, t: H.H) -> To:
  tele.open.at(W.wnf(w, t))

# tele_fill: each argument for the next binder (o: the binder, once open)
def tele.fill.go(fuel: Nat, +w: W.W, +T: H.H, xs: List<&2, H.H>, o: Maybe<&2, To>) -> H.H:
  match fuel xs o:
    case _ Nil{} _:
      T
    case 0n Con{x, r} _:
      T
    case 1n+f Con{x, r} None{}:
      tele.fill.go(f, w, T, Con{x, r}, Some{tele.open(w, T)})
    case 1n+f Con{x, r} Some{ToAll{q, k, A, cl}}:
      tele.fill.go(f, w, W.apc(W.w.real(w), cl, x), r, None{})
    case 1n+f Con{x, r} Some{ToEnd{t}}:
      t

def tele.fill(+w: W.W, T: H.H, xs: List<&2, H.H>) -> H.H:
  tele.fill.go(4294967295n, w, T, xs, None{})

# a binder of a telescope: its quantity, name and type
type Dom is Data:
  Dom{q: C.Q, k: String, A: H.H}

def dom.live(d: Dom) -> Bool:
  match d:
    case Dom{C.QN{}, k, A}:
      False{}
    case _:
      True{}

def dom.A(d: Dom) -> H.H:
  match d:
    case Dom{q, k, A}:
      A

# tele_unbind: the binders, each opened on Var(k, its index), and the rest
type Tu is Data:
  Tu{doms: List<&2, Dom>, ret: H.H}

def tele.unbind.go(fuel: Nat, +w: W.W, o: To, +n: U32, acc: List<&2, Dom>) -> Tu:
  match fuel o:
    case 0n _:
      Tu{List.reverse(&2, Dom, acc), H.HEfq{C.NoSp{}}}
    case 1n+f ToAll{q, +k, A, cl}:
      tele.unbind.go(f, w, tele.open(w, W.apc(W.w.real(w), cl, H.HVar{k, n, C.NoSp{}})), (n + 1 : U32), Dom{q, k, A} <> acc)
    case 1n+f ToEnd{r}:
      Tu{List.reverse(&2, Dom, acc), r}

def tele.unbind(+w: W.W, T: H.H) -> Tu:
  tele.unbind.go(4294967295n, w, tele.open(w, T), 0, Nil{})

def tu.doms(t: Tu) -> List<&2, Dom>:
  match t:
    case Tu{d, r}:
      d

def tu.ret(t: Tu) -> H.H:
  match t:
    case Tu{d, r}:
      r

# the last n of xs
def last.n(-A: Data, +xs: List<&2, A>, +n: U32) -> List<&2, A>:
  List.drop(&2, A, xs, (List.length(&2, A, xs) - U32.to_nat(n) : Nat))

# ctr_tail: a constructor's own binders (its fields), its datatype's
# parameters left open
def ctr.tail(+bk: Bk, c: W.Cr) -> List<&2, Dom>:
  match c:
    case W.Cr{k, +n, T, f}:
      last.n(Dom, tu.doms(tele.unbind(bk.w(bk), T)), n)

def cr.n(c: Maybe<&2, W.Cr>) -> U32:
  match c:
    case Some{W.Cr{k, n, T, f}}:
      n
    case None{}:
      0

# ctr_doms(c, xs): a constructor's live fields' types, its datatype's
# arguments xs filled in (or its parameters left open)
def doms.live.As(ds: List<&2, Dom>) -> List<&2, H.H>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, r}:
      keep.if(dom.live(d), dom.A(d), doms.live.As(r))

def ctr.doms.T(+bk: Bk, +T: H.H, xs: Maybe<&2, List<&2, H.H>>) -> H.H:
  match xs:
    case Some{ys}:
      tele.fill(bk.w(bk), T, ys)
    case None{}:
      T

def ctr.doms(+bk: Bk, c: W.Cr, xs: Maybe<&2, List<&2, H.H>>) -> List<&2, H.H>:
  match c:
    case W.Cr{k, +n, +T, f}:
      doms.live.As(last.n(Dom, tu.doms(tele.unbind(bk.w(bk), ctr.doms.T(bk, T, xs))), n))

def crs.doms(+bk: Bk, cs: List<&2, W.Cr>, +xs: Maybe<&2, List<&2, H.H>>) -> List<&2, H.H>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, r}:
      List.append(&2, H.H, ctr.doms(bk, c, xs), crs.doms(bk, r, xs))

def td.crs(t: W.Td) -> List<&2, W.Cr>:
  match t:
    case W.TdAdt{n, g, T, cs, b}:
      cs
    case _:
      Nil{}

def td.is.adt(t: W.Td) -> Bool:
  match t:
    case W.TdAdt{n, g, T, cs, b}:
      True{}
    case _:
      False{}

# a datatype's own parameters (tele_unbind(tld.T).doms), none for another
def adt.doms(+bk: Bk, t: W.Td) -> List<&2, Dom>:
  match t:
    case W.TdAdt{n, g, T, cs, b}:
      tu.doms(tele.unbind(bk.w(bk), T))
    case _:
      Nil{}

# Holds
# -----

# bend.ts's node names (an HTerm's $), as ty_tag reads them
def h.tag(t: H.H) -> String:
  match t:
    case H.HVar{k, i, s}:
      "Var"
    case H.HVal{k, i, s, v}:
      "Var"
    case H.HRef{k, s, b}:
      "Ref"
    case H.HLet{bs, cl, s}:
      "Let"
    case H.HTyp{g, s}:
      "Typ"
    case H.HQnt{s}:
      "Qnt"
    case H.HQua{q, s}:
      "Qua"
    case H.HMin{a, b, s}:
      "Min"
    case H.HAll{q, k, i, A, cl, s}:
      "All"
    case H.HLam{k, i, cl, s, q}:
      "Lam"
    case H.HApp{f, x, s}:
      "App"
    case H.HAdt{k, x, r, s}:
      "ADT"
    case H.HCtr{k, x, s}:
      "Ctr"
    case H.HMat{k, h, m, s}:
      "Mat"
    case H.HEfq{s}:
      "Efq"
    case H.HEql{a, b, T, s}:
      "Eql"
    case H.HRfl{s}:
      "Rfl"
    case H.HRwt{e, p, f, s}:
      "Rwt"
    case H.HHol{k, s}:
      "Hol"
    case H.HAnn{x, T, s}:
      "Ann"
    case _:
      "Lit"

def str.in(xs: List<&2, String>, +k: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, r}:
      Bool.or(String.eq(x, k), str.in(r, k))

# what ty_holds seeks: a family by name, or a set of node tags (or their
# complement)
type Hp is Data:
  HpFam{k: String}
  HpTag{tags: List<&2, String>, not: Bool}

def ty.is.adt(t: H.H, +k: String) -> Bool:
  match t:
    case H.HAdt{a, x, r, s}:
      String.eq(a, k)
    case _:
      False{}

def hp.hit(+p: Hp, +t: H.H) -> Bool:
  match p:
    case HpFam{k}:
      ty.is.adt(t, k)
    case HpTag{tags, not}:
      Bool.xor(str.in(tags, h.tag(t)), not)

def VALP() -> Hp:
  HpTag{["ADT", "Qnt", "Eql"], True{}}

def UMAX() -> U32:
  4294967295

# a walk's state: instances met (seen, n of them), each family's shortest
# value keys on the path (on), and the lowest instance re-met (low)
type Hw is Data:
  Hw{seen: Map<&2, U32>, n: U32, on: Map<&2, List<&2, U32>>, low: U32}

def hw.new() -> Hw:
  Hw{Map.new(&2, U32), 0, Map.new(&2, List<&2, U32>), UMAX()}

type Hr is Data:
  Hr{r: Bool, bs: List<&2, Bool>, w: Hw}

def hr.r(+h: Hr) -> Bool:
  match h:
    case Hr{r, bs, w}:
      r

def hr.bs(+h: Hr) -> List<&2, Bool>:
  match h:
    case Hr{r, bs, w}:
      bs

def hr.w(+h: Hr) -> Hw:
  match h:
    case Hr{r, bs, w}:
      w

type Hj is Data:
  HjA{A: H.H}
  HjT{t: H.H}
  HjAk{hit: Bool, word: Bool, k: String, x: List<&2, H.H>}
  HjV{K: H.H}
  HjVt{k: H.H}
  HjVs{ds: List<&2, Dom>, xs: List<&2, H.H>}
  HjAny{ts: List<&2, H.H>}
  HjAnyK{hit: Bool, ts: List<&2, H.H>}
  HjAdt{k: String, x: List<&2, H.H>}
  HjAdt2{k: String, x: List<&2, H.H>, vs: List<&2, Bool>}
  HjAdt3{hit: Bool, k: String, x: List<&2, H.H>, vs: List<&2, Bool>}
  HjAdt4{at: Maybe<&2, U32>, adt: Bool, k: String, x: List<&2, H.H>, vs: List<&2, Bool>, xs: List<&2, String>, re: Bool, ys: Maybe<&2, List<&2, U32>>, key: String}
  HjAdt5{r: Bool, n: U32, low: U32, k: String, ys: Maybe<&2, List<&2, U32>>}

# the arguments whose parameter is no value (ty_holds looks into them)
def not.vals(xs: List<&2, H.H>, vs: List<&2, Bool>) -> List<&2, H.H>:
  match xs vs:
    case Con{x, r} Con{v, e}:
      keep.if(Bool.not(v), x, not.vals(r, e))
    case Con{x, r} Nil{}:
      x <> not.vals(r, Nil{})
    case Nil{} _:
      Nil{}

def key.if(z: Bool, x: H.H) -> String:
  match z:
    case True{}:
      K.tkey([x])
    case False{}:
      ""

# each argument's key if its parameter is a value, else ""
def keys.of(xs: List<&2, H.H>, vs: List<&2, Bool>) -> List<&2, String>:
  match xs vs:
    case Con{x, r} Con{v, e}:
      key.if(v, x) <> keys.of(r, e)
    case Con{x, r} Nil{}:
      "" <> keys.of(r, Nil{})
    case Nil{} _:
      Nil{}

def slen(+s: String) -> U32:
  U32.from_nat(String.length(s))

# whether a value key grew past the family's on the path
def re.go(xs: List<&2, String>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Con{+x, r} Con{+y, e}:
      Bool.or(U32.is_gt(slen(x), y), re.go(r, e))
    case _ _:
      False{}

def re.of(+xs: List<&2, String>, ys: Maybe<&2, List<&2, U32>>) -> Bool:
  match ys:
    case Some{l}:
      re.go(xs, l)
    case None{}:
      False{}

def adt.key(+k: String, re: Bool, +xs: List<&2, String>) -> String:
  match re:
    case True{}:
      k ++ "\t"
    case False{}:
      k ++ "\n" ++ String.join(xs, "\n")

def mins.go(xs: List<&2, String>, ys: List<&2, U32>) -> List<&2, U32>:
  match xs ys:
    case Con{+x, r} Con{+y, e}:
      U32.min(slen(x), y) <> mins.go(r, e)
    case Con{+x, r} Nil{}:
      slen(x) <> mins.go(r, Nil{})
    case Nil{} _:
      Nil{}

def mins.of(+xs: List<&2, String>, ys: Maybe<&2, List<&2, U32>>) -> List<&2, U32>:
  match ys:
    case Some{l}:
      mins.go(xs, l)
    case None{}:
      mins.go(xs, Nil{})

def us.go(xs: List<&2, H.H>, vs: List<&2, Bool>, +re: Bool) -> List<&2, H.H>:
  match xs vs:
    case Con{x, r} Con{+v, e}:
      Bool.pick(H.H, Bool.and(re, v), DUMMY(), x) <> us.go(r, e, re)
    case Con{x, r} Nil{}:
      x <> us.go(r, Nil{}, re)
    case Nil{} _:
      Nil{}

def on.back(+k: String, ys: Maybe<&2, List<&2, U32>>, on: Map<&2, List<&2, U32>>) -> Map<&2, List<&2, U32>>:
  match ys:
    case Some{l}:
      Map.set(&2, List<&2, U32>, on, k, l)
    case None{}:
      Map.del(&2, List<&2, U32>, on, k)

def at.low(at: Maybe<&2, U32>, +low: U32) -> U32:
  match at:
    case Some{+a}:
      U32.min(low, a)
    case None{}:
      low

# ty_holds(A, p) (HjA) and ty_value(K) (HjV, its own walk): whether A holds
# a type p seeks. A datatype p does not hit, other than the words, is looked
# into per instance; once it re-enters its own family with one of its value
# arguments grown, those count as unknown (DUMMY). (comp.ts caches an
# answer per file only where a new walk agrees, FL.hold; bendbis walks.)
def hold.go(+fuel: Nat, +bk: Bk, j: Hj, +p: Hp, w: Hw) -> Hr:
  match fuel j:
    case 0n _:
      Hr{False{}, Nil{}, w}
    case 1n+f HjA{A}:
      hold.go(f, bk, HjT{ty.wnf(bk.w(bk), A)}, p, w)
    case 1n+f HjT{H.HLam{k, i, cl, s, q}}:
      hold.go(f, bk, HjA{W.apc(bk.real(bk), cl, DUMMY())}, p, w)
    case 1n+f HjT{H.HAdt{+k, +x, +r, +s}}:
      hold.go(f, bk, HjAk{hp.hit(p, H.HAdt{k, x, r, s}), Bool.or(String.eq(k, "U32"), Bool.or(String.eq(k, "F32"), String.eq(k, "Nat"))), k, x}, p, w)
    case 1n+f HjT{t}:
      Hr{hp.hit(p, t), Nil{}, w}
    case 1n+f HjAk{True{}, z, k, x}:
      Hr{True{}, Nil{}, w}
    case 1n+f HjAk{False{}, True{}, k, x}:
      Hr{False{}, Nil{}, w}
    case 1n+f HjAk{False{}, False{}, k, x}:
      hold.go(f, bk, HjAdt{k, x}, p, w)
    case 1n+f HjV{K}:
      hold.go(f, bk, HjVt{ty.wnf(bk.w(bk), K)}, p, w)
    case 1n+f HjVt{H.HAll{q, k, i, A, cl, s}}:
      hold.go(f, bk, HjV{W.apc(bk.real(bk), cl, DUMMY())}, p, w)
    case 1n+f HjVt{k}:
      +h = hold.go(f, bk, HjT{k}, VALP(), hw.new())
      Hr{Bool.not(hr.r(h)), Nil{}, w}
    case 1n+f HjVs{ds, Nil{}}:
      Hr{False{}, Nil{}, w}
    case 1n+f HjVs{Nil{}, Con{x, xr}}:
      +h = hold.go(f, bk, HjVs{Nil{}, xr}, p, w)
      Hr{False{}, False{} <> hr.bs(h), hr.w(h)}
    case 1n+f HjVs{Con{d, dr}, Con{x, xr}}:
      +v = hold.go(f, bk, HjV{dom.A(d)}, p, hw.new())
      +h = hold.go(f, bk, HjVs{dr, xr}, p, w)
      Hr{False{}, hr.r(v) <> hr.bs(h), hr.w(h)}
    case 1n+f HjAny{Nil{}}:
      Hr{False{}, Nil{}, w}
    case 1n+f HjAny{Con{t, r}}:
      +a = hold.go(f, bk, HjA{t}, p, w)
      hold.go(f, bk, HjAnyK{hr.r(a), r}, p, hr.w(a))
    case 1n+f HjAnyK{True{}, r}:
      Hr{True{}, Nil{}, w}
    case 1n+f HjAnyK{False{}, r}:
      hold.go(f, bk, HjAny{r}, p, w)
    case 1n+f HjAdt{+k, +x}:
      +v = hold.go(f, bk, HjVs{adt.doms(bk, bk.td(bk, k)), x}, p, w)
      hold.go(f, bk, HjAdt2{k, x, hr.bs(v)}, p, hr.w(v))
    case 1n+f HjAdt2{k, +x, +vs}:
      +a = hold.go(f, bk, HjAny{not.vals(x, vs)}, p, w)
      hold.go(f, bk, HjAdt3{hr.r(a), k, x, vs}, p, hr.w(a))
    case 1n+f HjAdt3{True{}, k, x, vs}:
      Hr{True{}, Nil{}, w}
    case 1n+f HjAdt3{False{}, +k, +x, +vs}:
      match w:
        case Hw{+seen, n, +on, low}:
          +xs = keys.of(x, vs)
          +ys = C.mp.find(List<&2, U32>, on, k)
          +re = re.of(xs, ys)
          +key = adt.key(k, re, xs)
          hold.go(f, bk, HjAdt4{C.mp.find(U32, seen, key), td.is.adt(bk.td(bk, k)), k, x, vs, xs, re, ys, key}, p, Hw{seen, n, on, low})
    case 1n+f HjAdt4{at, False{}, k, x, vs, xs, re, ys, key}:
      match w:
        case Hw{seen, n, on, +low}:
          Hr{False{}, Nil{}, Hw{seen, n, on, at.low(at, low)}}
    case 1n+f HjAdt4{Some{a}, True{}, k, x, vs, xs, re, ys, key}:
      match w:
        case Hw{seen, n, on, +low}:
          Hr{False{}, Nil{}, Hw{seen, n, on, U32.min(low, a)}}
    case 1n+f HjAdt4{None{}, True{}, +k, x, vs, +xs, re, +ys, key}:
      match w:
        case Hw{seen, +n, on, +low}:
          +b = hold.go(f, bk, HjAny{crs.doms(bk, td.crs(bk.td(bk, k)), Some{us.go(x, vs, re)})}, p, Hw{Map.set(&2, U32, seen, key, n), (n + 1 : U32), Map.set(&2, List<&2, U32>, on, k, mins.of(xs, ys)), UMAX()})
          hold.go(f, bk, HjAdt5{hr.r(b), n, low, k, ys}, p, hr.w(b))
    case 1n+f HjAdt5{r, n0, +low0, +k, ys}:
      match w:
        case Hw{seen, n, on, +low}:
          Hr{r, Nil{}, Hw{seen, n, on.back(k, ys, on), U32.min(low0, low)}}

# ty_holds(A, p)
def ty.holds(+bk: Bk, A: H.H, +p: Hp) -> Bool:
  hr.r(hold.go(4294967295n, bk, HjA{A}, p, hw.new()))

# ty_value(K)
def ty.value(+bk: Bk, K: H.H) -> Bool:
  hr.r(hold.go(4294967295n, bk, HjV{K}, VALP(), hw.new()))

# Lays
# ----

# a word's kind: w32, w64 or a box
type Ki is Data:
  KW{}
  KD{}
  KB{}

# a layout: its words' kinds, and (a datatype's) each constructor's fields'
# layouts (Lay's arms, in order)
type Lay is Data:
  Lay{id: U32, ks: List<&2, Ki>, am: Bool, ar: List<&2, Arm>}

type Arm is Data:
  Arm{k: String, ls: List<&2, Lay>}

def W32() -> Lay:
  Lay{1, [KW{}], False{}, Nil{}}

def W64() -> Lay:
  Lay{2, [KD{}], False{}, Nil{}}

def BOX() -> Lay:
  Lay{3, [KB{}], False{}, Nil{}}

def WIDE() -> U32:
  247

# Probes and the file's state
# ---------------------------

# a binder opened: its probes and its body (comp.ts's Open)
type Op is Data:
  Op{ps: List<&2, H.H>, b: H.H}

def op.ps(+o: Op) -> List<&2, H.H>:
  match o:
    case Op{ps, b}:
      ps

def op.b(+o: Op) -> H.H:
  match o:
    case Op{ps, b}:
      b

# fun_of's answer: the parameters it takes (n), its body (h, term_higher of
# the elaborated body), its live parameters and its lays' count
type Fn is Data:
  Fn{n: U32, h: Maybe<&2, H.H>, live: List<&2, Dom>, nl: U32, lays: List<&2, Lay>, ret: Lay}

def fn.nl(+f: Fn) -> U32:
  match f:
    case Fn{n, h, live, nl, lays, ret}:
      nl

def fn.h(+f: Fn) -> H.H:
  match f:
    case Fn{n, h, live, nl, lays, ret}:
      Maybe.default(&2, H.H, h, H.HEfq{C.NoSp{}})

# the file's state these layers keep: the next probe (PROBES.length), the
# next binder tag, each tagged binder's opening (FL.opens) and fun_of's
# answers (FL.funs)
type St is Data:
  St{pn: U32, tg: U32, lid: U32, os: Map<&2, Op>, fs: Map<&2, Fn>, ls: Map<&2, Lay>, nd: Map<&2, Lay>, um: Map<&2, Map<&2, U32>>}

# A binder's identity: comp.ts keys FL.opens by the JS object; here each
# Lam (its i, which term_lower never reads) and Let (its first binding's
# i) the compiler meets outside a closure is tagged, TAG and up, when it
# is made (term_higher's answer, a body opened), as each JS object is new.
def TAG() -> U32:
  2147483648

def fl.st0() -> St:
  St{1, TAG(), 4, Map.new(&2, Op), Map.new(&2, Fn), Map.new(&2, Lay), Map.new(&2, Lay), Map.new(&2, Map<&2, U32>)}

# Tags
# ----

type Hs is Data:
  Hs{hs: List<&2, H.H>, n: U32}

def hs.hs(+r: Hs) -> List<&2, H.H>:
  match r:
    case Hs{hs, n}:
      hs

def hs.n(+r: Hs) -> U32:
  match r:
    case Hs{hs, n}:
      n

def hs.head(hs: List<&2, H.H>) -> H.H:
  match hs:
    case Con{h, t}:
      h
    case Nil{}:
      H.HEfq{C.NoSp{}}

def hb.tag(bs: List<&2, H.HB>) -> U32:
  match bs:
    case Con{H.HB{k, i, q, v}, t}:
      i
    case Nil{}:
      0

# a binder's tag, or 0 for another node
def bind.tag(t: H.H) -> U32:
  match t:
    case H.HLam{k, i, cl, s, q}:
      i
    case H.HLet{bs, cl, s}:
      hb.tag(bs)
    case _:
      0

def is.binder(t: H.H) -> Bool:
  match t:
    case H.HLam{k, i, cl, s, q}:
      True{}
    case H.HLet{bs, cl, s}:
      True{}
    case _:
      False{}

# whether t is a binder not tagged yet (it takes a tag). Tags step by
# TAGW: a Lam's tag keeps its own index (bend.ts's Lam i, its depth, which
# the emitter's Var(x.k, x.i) reads) below TAGW, capped at TAGW - 1
def TAGW() -> U32:
  1024

def rt.need(+t: H.H) -> U32:
  Bool.pick(U32, Bool.and(is.binder(t), U32.is_lt(bind.tag(t), TAG())), TAGW(), 0)

# a Lam's own index, through its tag
def lam.i0(+i: U32) -> U32:
  Bool.pick(U32, U32.is_ge(i, TAG()), U32.mod((i - TAG() : U32), TAGW()), i)

def tag.lam(+tg: U32, +i: U32) -> U32:
  (tg + U32.min(i, (TAGW() - 1 : U32)) : U32)

def hb.vals(bs: List<&2, H.HB>) -> List<&2, H.H>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{H.HB{k, i, q, v}, t}:
      v <> hb.vals(t)

# the parts the tagging walks: a node's parts outside binders; none for a
# tagged binder (made earlier, so tagged then), a cell or a type
def rt.kids(t: H.H) -> List<&2, H.H>:
  match t:
    case H.HLet{+bs, cl, s}:
      Bool.pick(List<&2, H.H>, U32.is_lt(hb.tag(bs), TAG()), hb.vals(bs), Nil{})
    case H.HApp{f, x, s}:
      [f, x]
    case H.HCtr{k, x, s}:
      x
    case H.HMat{k, h, m, s}:
      [h, m]
    case H.HRwt{e, p, f, s}:
      [e, p, f]
    case H.HAnn{x, T, s}:
      [x]
    case _:
      Nil{}

# the first binding takes the tag, each value its walked self
def hb.put(bs: List<&2, H.HB>, +tg: U32, hs: List<&2, H.H>, +first: Bool) -> List<&2, H.HB>:
  match bs hs:
    case Con{H.HB{k, i, q, v}, t} Con{h, r}:
      H.HB{k, Bool.pick(U32, first, tg, i), q, h} <> hb.put(t, tg, r, False{})
    case bs _:
      bs

def rt.lam(z: Bool, k: String, +i: U32, cl: H.Cl, s: C.Sp, q: C.Q, +tg: U32) -> H.H:
  match z:
    case True{}:
      H.HLam{k, tag.lam(tg, i), cl, s, q}
    case False{}:
      H.HLam{k, i, cl, s, q}

def rt.let(z: Bool, bs: List<&2, H.HB>, cl: H.Cl, s: C.Sp, +tg: U32, hs: List<&2, H.H>) -> H.H:
  match z:
    case True{}:
      H.HLet{hb.put(bs, tg, hs, True{}), cl, s}
    case False{}:
      H.HLet{bs, cl, s}

# the node rebuilt from its walked parts, a binder tagged tg if it needs one
def rt.put(t: H.H, +tg: U32, hs: List<&2, H.H>) -> H.H:
  match t hs:
    case H.HLam{k, +i, cl, s, q} _:
      rt.lam(U32.is_lt(i, TAG()), k, i, cl, s, q, tg)
    case H.HLet{+bs, cl, s} hs:
      rt.let(U32.is_lt(hb.tag(bs), TAG()), bs, cl, s, tg, hs)
    case H.HApp{f, x, s} Con{a, Con{b, _}}:
      H.HApp{a, b, s}
    case H.HCtr{k, x, s} hs:
      H.HCtr{k, hs, s}
    case H.HMat{k, h, m, s} Con{a, Con{b, _}}:
      H.HMat{k, a, b, s}
    case H.HRwt{e, p, f, s} Con{a, Con{b, Con{c, _}}}:
      H.HRwt{a, b, c, s}
    case H.HAnn{x, T, s} Con{a, _}:
      H.HAnn{a, T, s}
    case t _:
      t

# tag each untagged binder of ts outside closures (tags from tg up)
def rt.go(+fuel: Nat, ts: List<&2, H.H>, +tg: U32) -> Hs:
  match fuel ts:
    case 0n ts:
      Hs{ts, tg}
    case _ Nil{}:
      Hs{Nil{}, tg}
    case 1n+f Con{+t, r}:
      +c = rt.go(f, rt.kids(t), (tg + rt.need(t) : U32))
      +d = rt.go(f, r, hs.n(c))
      Hs{rt.put(t, tg, hs.hs(c)) <> hs.hs(d), hs.n(d)}

def rt.one(t: H.H, +tg: U32) -> Hs:
  rt.go(4294967295n, [t], tg)

# Opening
# -------

type OpS is Data:
  OpS{o: Op, st: St}

def ops.o(+r: OpS) -> Op:
  match r:
    case OpS{o, st}:
      o

def ops.st(+r: OpS) -> St:
  match r:
    case OpS{o, st}:
      st

def probe.of(k: String, n: U32) -> H.H:
  H.HVar{k, n, C.NoSp{}}

def let.probes(bs: List<&2, H.HB>, +n: U32) -> List<&2, H.H>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{H.HB{k, i, q, v}, t}:
      H.HVar{k, n, C.NoSp{}} <> let.probes(t, (n + 1 : U32))

def op.store(z: Bool, +key: String, +o: Op, st: St) -> OpS:
  match z st:
    case True{} St{pn, tg, lid, os, fs, ls, nd, um}:
      OpS{o, St{pn, tg, lid, Map.set(&2, Op, os, key, o), fs, ls, nd, um}}
    case False{} st:
      OpS{o, st}

def op.fin(+ps: List<&2, H.H>, +key: String, z: Bool, +r: Hs, +pn: U32, +lid: U32, os: Map<&2, Op>, fs: Map<&2, Fn>, ls: Map<&2, Lay>, nd: Map<&2, Lay>, um: Map<&2, Map<&2, U32>>) -> OpS:
  op.store(z, key, Op{ps, hs.head(hs.hs(r))}, St{pn, hs.n(r), lid, os, fs, ls, nd, um})

# a pre-opened binder's probes: its closure's own probe numbers (ClO's
# ps), under its binders' names (probe.of)
def clo.probes(bs: List<&2, H.HB>, ns: List<&2, U32>) -> List<&2, H.H>:
  match bs ns:
    case Con{H.HB{k, i, q, v}, t} Con{+n, r}:
      probe.of(k, n) <> clo.probes(t, r)
    case _ _:
      Nil{}

# a binder's first opening: fresh probes, the body read on them, tagged.
# A pre-opened binder (ClO: comp.ts's let_open and arm_self, whose opening
# is stored in FL.opens when it is built) opens to its own probes and body,
# as comp.ts's term_open answers it from FL.opens: no fresh probe, no
# substitution. (bendbis met such binders missing from os, so each was
# substituted afresh: 112,073 times on TrainDense.bend, half its emission.)
def op.new(+bk: Bk, t: H.H, st: St) -> OpS:
  match t st:
    case H.HLam{+k, +i, H.ClO{Con{+n, Nil{}}, b}, s, q} st:
      op.store(U32.is_ge(i, TAG()), U32.show(i), Op{[probe.of(k, n)], b}, st)
    case H.HLet{+bs, H.ClO{ns, b}, s} st:
      op.store(U32.is_ge(hb.tag(bs), TAG()), U32.show(hb.tag(bs)), Op{clo.probes(bs, ns), b}, st)
    case H.HLam{+k, +i, cl, s, q} St{+pn, +tg, +lid, os, fs, ls, nd, um}:
      +p = probe.of(k, pn)
      op.fin([p], U32.show(i), U32.is_ge(i, TAG()), rt.one(W.apc(bk.real(bk), cl, p), tg), (pn + 1 : U32), lid, os, fs, ls, nd, um)
    case H.HLet{+bs, cl, s} St{+pn, +tg, +lid, os, fs, ls, nd, um}:
      +ps = let.probes(bs, pn)
      op.fin(ps, U32.show(hb.tag(bs)), U32.is_ge(hb.tag(bs), TAG()), rt.one(W.apL(cl, ps), tg), (pn + U32.from_nat(List.length(&2, H.H, ps)) : U32), lid, os, fs, ls, nd, um)
    case t st:
      OpS{Op{Nil{}, t}, st}

def op.hit(+bk: Bk, t: H.H, m: Maybe<&2, Op>, st: St) -> OpS:
  match m:
    case Some{o}:
      OpS{o, st}
    case None{}:
      op.new(bk, t, st)

# term_open: a Lam's or a Let's probes and body, opened once per binder
def term.open(+bk: Bk, +t: H.H, st: St) -> OpS:
  match st:
    case St{pn, tg, lid, +os, fs, ls, nd, um}:
      op.hit(bk, t, C.mp.find(Op, os, U32.show(bind.tag(t))), St{pn, tg, lid, os, fs, ls, nd, um})

# Terms
# -----

# comp.ts's term_force: through a variable's value, then a literal's first
# layer (a Nat past NAT_LITERAL_MAX is U32.to_nat of its word)
def lit.call(+v: U32) -> H.H:
  H.HApp{H.HRef{"U32.to_nat", C.NoSp{}, False{}}, H.HU32{v, C.NoSp{}}, C.NoSp{}}

def cf.nat(z: Bool, +v: U32, sp: C.Sp) -> H.H:
  match z:
    case True{}:
      lit.call(v)
    case False{}:
      W.lit_step(H.HNat{v, sp})

def cf.lit(s: H.H) -> H.H:
  match s:
    case H.HNat{+v, sp}:
      cf.nat(U32.is_gt(v, 256), v, sp)
    case H.HBig{v, sp}:
      H.HApp{H.HRef{"U32.to_nat", C.NoSp{}, False{}}, H.HBig{v, sp}, C.NoSp{}}
    case H.HU32{v, sp}:
      W.lit_step(H.HU32{v, sp})
    case H.HF32{v, sp}:
      W.lit_step(H.HF32{v, sp})
    case H.HStr{v, sp}:
      W.lit_step(H.HStr{v, sp})
    case s:
      s

def cf.force(t: H.H) -> H.H:
  cf.lit(H.h.force(t))

# comp.ts's term_strip
def cf.strip(t: H.H) -> H.H:
  cf.lit(H.h.strip(t))

# ty_ann
def ty.ann.at(v: H.H) -> Maybe<&2, H.H>:
  match v:
    case H.HAnn{x, T, s}:
      Some{T}
    case _:
      None{}

def ty.ann(t: H.H) -> Maybe<&2, H.H>:
  ty.ann.at(cf.force(t))

# term_const: a literal tree (a Nat literal within the cap)
type Ck is Data:
  CkY{}
  CkN{}
  CkC{xs: List<&2, H.H>}

def ck.of(s: H.H) -> Ck:
  match s:
    case H.HNat{+v, sp}:
      Bool.pick(Ck, U32.is_gt(v, 256), CkN{}, CkY{})
    case H.HU32{v, sp}:
      CkY{}
    case H.HF32{v, sp}:
      CkY{}
    case H.HStr{v, sp}:
      CkY{}
    case H.HCtr{k, x, sp}:
      CkC{x}
    case _:
      CkN{}

def cks.of(xs: List<&2, H.H>) -> List<&2, Ck>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      ck.of(H.h.strip(x)) <> cks.of(r)

def cf.consts(fuel: Nat, cs: List<&2, Ck>) -> Bool:
  match fuel cs:
    case 0n _:
      False{}
    case _ Nil{}:
      True{}
    case 1n+f Con{CkY{}, r}:
      cf.consts(f, r)
    case 1n+f Con{CkN{}, r}:
      False{}
    case 1n+f Con{CkC{xs}, r}:
      cf.consts(f, List.append(&2, Ck, cks.of(xs), r))

def cf.const(t: H.H) -> Bool:
  cf.consts(4294967295n, [ck.of(H.h.strip(t))])

# ctr_flds: a constructor's live fields
def flds.keep(xs: List<&2, H.H>, ds: List<&2, Dom>) -> List<&2, H.H>:
  match xs ds:
    case Nil{} _:
      Nil{}
    case Con{x, r} Nil{}:
      x <> flds.keep(r, Nil{})
    case Con{x, r} Con{d, e}:
      keep.if(dom.live(d), x, flds.keep(r, e))

def flds.of(+bk: Bk, m: Maybe<&2, W.Cr>, xs: List<&2, H.H>) -> List<&2, H.H>:
  match m:
    case Some{c}:
      flds.keep(xs, ctr.tail(bk, c))
    case None{}:
      xs

def ctr.flds(+bk: Bk, +k: String, xs: List<&2, H.H>) -> List<&2, H.H>:
  flds.of(bk, bk.cr(bk, k), xs)

# Lays, computed
# --------------

def lay.n(+l: Lay) -> Nat:
  match l:
    case Lay{id, ks, am, ar}:
      List.length(&2, Ki, ks)

def doms.As(ds: List<&2, Dom>) -> List<&2, H.H>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, r}:
      dom.A(d) <> doms.As(r)

def ki.max(a: Ki, b: Ki) -> Ki:
  match a b:
    case KB{} _:
      KB{}
    case _ KB{}:
      KB{}
    case KD{} _:
      KD{}
    case _ KD{}:
      KD{}
    case _ _:
      KW{}

# position by position the widest (a missing word is a w32)
def ks.max(a: List<&2, Ki>, b: List<&2, Ki>) -> List<&2, Ki>:
  match a b:
    case Con{x, r} Con{y, e}:
      ki.max(x, y) <> ks.max(r, e)
    case Nil{} b:
      b
    case a Nil{}:
      a

def lays.ks(ls: List<&2, Lay>) -> List<&2, Ki>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{Lay{id, ks, am, ar}, r}:
      List.append(&2, Ki, ks, lays.ks(r))

def arms.ks(xs: List<&2, Arm>, acc: List<&2, Ki>) -> List<&2, Ki>:
  match xs:
    case Nil{}:
      acc
    case Con{Arm{k, ls}, r}:
      arms.ks(r, ks.max(acc, lays.ks(ls)))

# lay_pack: a tag word if more than one arm, then each position's widest
def lay.pack(+xs: List<&2, Arm>) -> Lay:
  Lay{0, List.append(&2, Ki, Bool.pick(List<&2, Ki>, Nat.is_gt(List.length(&2, Arm, xs), 1n), [KW{}], Nil{}), arms.ks(xs, Nil{})), True{}, xs}

def lay.stamp(+id: U32, l: Lay) -> Lay:
  match l:
    case Lay{3, ks, am, ar}:
      Lay{3, ks, am, ar}
    case Lay{old, ks, am, ar}:
      Lay{id, ks, am, ar}

def lay.wide(+l: Lay) -> Lay:
  Bool.pick(Lay, Nat.is_gt(lay.n(l), U32.to_nat(WIDE())), BOX(), l)

def word.lay(+k: String) -> Maybe<&2, Lay>:
  Bool.pick(Maybe<&2, Lay>, Bool.or(String.eq(k, "U32"), String.eq(k, "F32")), Some{W32()}, Bool.pick(Maybe<&2, Lay>, String.eq(k, "Nat"), Some{W64()}, None{}))

def cr.k(+c: W.Cr) -> String:
  match c:
    case W.Cr{k, n, T, f}:
      k

def st.lay(+st: St, +key: String) -> Maybe<&2, Lay>:
  match st:
    case St{pn, tg, lid, os, fs, ls, nd, um}:
      C.mp.find(Lay, ls, key)

def st.lay.set(st: St, +key: String, l: Lay) -> St:
  match st:
    case St{pn, tg, lid, os, fs, ls, nd, um}:
      St{pn, tg, lid, os, fs, Map.set(&2, Lay, ls, key, l), nd, um}

def st.lay.fin(st: St, +key: String, l: Lay) -> Lr:
  match st:
    case St{pn, tg, +lid, os, fs, ls, nd, um}:
      +x = lay.stamp(lid, l)
      Lr{x, Nil{}, Nil{}, St{pn, tg, (lid + 1 : U32), os, fs, Map.set(&2, Lay, ls, key, x), nd, um}}

type Lr is Data:
  Lr{l: Lay, ls: List<&2, Lay>, ar: List<&2, Arm>, st: St}

def lr.l(+r: Lr) -> Lay:
  match r:
    case Lr{l, ls, ar, st}:
      l

def lr.ls(+r: Lr) -> List<&2, Lay>:
  match r:
    case Lr{l, ls, ar, st}:
      ls

def lr.ar(+r: Lr) -> List<&2, Arm>:
  match r:
    case Lr{l, ls, ar, st}:
      ar

def lr.st(+r: Lr) -> St:
  match r:
    case Lr{l, ls, ar, st}:
      st

type Lj is Data:
  LjA{A: H.H}
  LjT{t: H.H}
  LjW{w: Maybe<&2, Lay>, t: H.H}
  LjM{m: Maybe<&2, Lay>, k: String, x: List<&2, H.H>, key: String}
  LjS{box: Bool, k: String, x: List<&2, H.H>, key: String}
  LjL{As: List<&2, H.H>}
  LjC{cs: List<&2, W.Cr>, x: List<&2, H.H>}

# whether a datatype instance is a box before its arms: an Array, an
# IO.OP, no datatype, or one whose fields hold itself (maybe via a family)
def lay.boxed(+bk: Bk, +k: String) -> Bool:
  Bool.or(Bool.or(String.eq(k, "Array"), String.eq(k, "IO.OP")), Bool.or(Bool.not(td.is.adt(bk.td(bk, k))), hr.r(hold.go(4294967295n, bk, HjAny{crs.doms(bk, td.crs(bk.td(bk, k)), None{})}, HpFam{k}, hw.new()))))

# lay_of(A) (LjA), each of a list's (LjL), each constructor's arms (LjC):
# memoized per file by the instance's key (FL.lays), a box while its own
# arms are computed
def lay.go(+fuel: Nat, +bk: Bk, j: Lj, +st: St) -> Lr:
  match fuel j:
    case 0n _:
      Lr{BOX(), Nil{}, Nil{}, st}
    case 1n+f LjA{A}:
      lay.go(f, bk, LjT{ty.wnf(bk.w(bk), A)}, st)
    case 1n+f LjT{H.HAdt{+k, x, r, s}}:
      lay.go(f, bk, LjW{word.lay(k), H.HAdt{k, x, r, s}}, st)
    case 1n+f LjT{t}:
      Lr{BOX(), Nil{}, Nil{}, st}
    case 1n+f LjW{Some{l}, t}:
      Lr{l, Nil{}, Nil{}, st}
    case 1n+f LjW{None{}, H.HAdt{+k, +x, +r, +s}}:
      +key = K.tkey([H.HAdt{k, x, r, s}])
      lay.go(f, bk, LjM{st.lay(st, key), k, x, key}, st)
    case 1n+f LjW{None{}, t}:
      Lr{BOX(), Nil{}, Nil{}, st}
    case 1n+f LjM{Some{l}, k, x, key}:
      Lr{l, Nil{}, Nil{}, st}
    case 1n+f LjM{None{}, +k, x, key}:
      lay.go(f, bk, LjS{lay.boxed(bk, k), k, x, key}, st)
    case 1n+f LjS{True{}, k, x, +key}:
      Lr{BOX(), Nil{}, Nil{}, st.lay.set(st, key, BOX())}
    case 1n+f LjS{False{}, +k, x, +key}:
      +a = lay.go(f, bk, LjC{td.crs(bk.td(bk, k)), x}, st.lay.set(st, key, BOX()))
      st.lay.fin(lr.st(a), key, lay.wide(lay.pack(lr.ar(a))))
    case 1n+f LjL{Nil{}}:
      Lr{BOX(), Nil{}, Nil{}, st}
    case 1n+f LjL{Con{A, r}}:
      +a = lay.go(f, bk, LjA{A}, st)
      +b = lay.go(f, bk, LjL{r}, lr.st(a))
      Lr{BOX(), lr.l(a) <> lr.ls(b), Nil{}, lr.st(b)}
    case 1n+f LjC{Nil{}, x}:
      Lr{BOX(), Nil{}, Nil{}, st}
    case 1n+f LjC{Con{+c, r}, +x}:
      +a = lay.go(f, bk, LjL{ctr.doms(bk, c, Some{x})}, st)
      +b = lay.go(f, bk, LjC{r, x}, lr.st(a))
      Lr{BOX(), Nil{}, Arm{cr.k(c), lr.ls(a)} <> lr.ar(b), lr.st(b)}

def lay.of(+bk: Bk, A: H.H, st: St) -> Lr:
  lay.go(4294967295n, bk, LjA{A}, st)

# a node of more than WIDE words pads to a power of two
def pow2.go(fuel: Nat, z: Bool, +n: Nat, +p: Nat) -> Nat:
  match fuel z:
    case 1n+f False{}:
      pow2.go(f, Nat.is_le(n, Nat.add(p, p)), n, Nat.add(p, p))
    case _ _:
      p

def lay.pad(+l: Lay) -> Lay:
  match l:
    case Lay{id, +ks, am, ar}:
      +n = List.length(&2, Ki, ks)
      Bool.pick(Lay, Nat.is_gt(n, U32.to_nat(WIDE())), Lay{id, List.append(&2, Ki, ks, List.replicate(Ki, Nat.sub(pow2.go(64n, Nat.is_le(n, 1n), n, 1n), n), KW{})), am, ar}, Lay{id, ks, am, ar})

def node.fin(+k: String, r: Lr) -> Lr:
  match r:
    case Lr{l, ls, ar, St{pn, tg, +lid, os, fs, lm, nd, um}}:
      +x = lay.stamp(lid, lay.pad(lay.pack([Arm{k, ls}])))
      Lr{x, Nil{}, Nil{}, St{pn, tg, (lid + 1 : U32), os, fs, lm, Map.set(&2, Lay, nd, k, x), um}}

def cr.doms.of(+bk: Bk, m: Maybe<&2, W.Cr>) -> List<&2, H.H>:
  match m:
    case Some{c}:
      ctr.doms(bk, c, None{})
    case None{}:
      Nil{}

def node.hit(+bk: Bk, +k: String, m: Maybe<&2, Lay>, st: St) -> Lr:
  match m:
    case Some{l}:
      Lr{l, Nil{}, Nil{}, st}
    case None{}:
      node.fin(k, lay.go(4294967295n, bk, LjL{cr.doms.of(bk, bk.cr(bk, k))}, st))

# lay_node(k): a constructor's own node, once per file (FL.nodes)
def lay.node(+bk: Bk, +k: String, st: St) -> Lr:
  match st:
    case St{pn, tg, lid, os, fs, ls, +nd, um}:
      node.hit(bk, k, C.mp.find(Lay, nd, k), St{pn, tg, lid, os, fs, ls, nd, um})

# Defs
# ----

# def_raise's count, Infinity as INF; its `left` is biased by BIAS (it may
# go below 0)
def INF() -> U32:
  1073741824

def BIAS() -> U32:
  1073741824

type Ra is Data:
  Ra{n: U32, st: St}

def ra.n(+r: Ra) -> U32:
  match r:
    case Ra{n, st}:
      n

def ra.st(+r: Ra) -> St:
  match r:
    case Ra{n, st}:
      st

def ra.next(+left: U32) -> U32:
  Bool.pick(U32, U32.is_gt(left, BIAS()), (left - 1 : U32), BIAS())

def ra.one(+n: U32) -> U32:
  Bool.pick(U32, U32.is_ge(n, INF()), INF(), (n + 1 : U32))

def ra.lam(z: Bool, r: Ra) -> Ra:
  match z r:
    case True{} r:
      r
    case False{} Ra{+n, st}:
      Ra{ra.one(n), st}

# def_raise: how many lambdas a body takes past its left parameters (a
# match is a lambda over its constructor's fields)
def def.raise(+fuel: Nat, +bk: Bk, s: H.H, +left: U32, st: St) -> Ra:
  match fuel s:
    case 0n _:
      Ra{0, st}
    case 1n+f H.HLam{k, i, cl, sp, q}:
      +o = term.open(bk, H.HLam{k, i, cl, sp, q}, st)
      ra.lam(U32.is_gt(left, BIAS()), def.raise(f, bk, cf.strip(op.b(ops.o(o))), ra.next(left), ops.st(o)))
    case 1n+f H.HMat{+k, h, m, sp}:
      +a = def.raise(f, bk, cf.strip(h), ((left + cr.n(bk.cr(bk, k)) : U32) - 1 : U32), st)
      +b = def.raise(f, bk, cf.strip(m), left, ra.st(a))
      Ra{U32.min(ra.n(a), ra.n(b)), ra.st(b)}
    case 1n+f H.HEfq{sp}:
      Ra{INF(), st}
    case _ _:
      Ra{0, st}

type FnS is Data:
  FnS{f: Fn, st: St}

def fns.f(+r: FnS) -> Fn:
  match r:
    case FnS{f, st}:
      f

def fns.st(+r: FnS) -> St:
  match r:
    case FnS{f, st}:
      st

# term_higher(tld.e): the elaborated body on its carriers
def car.env(cs: List<&2, W.Car>, ev: H.Em) -> H.Em:
  match cs:
    case Nil{}:
      ev
    case Con{W.Car{+i, h}, r}:
      car.env(r, H.em.set(ev, (W.CAR() + i : U32), H.EvH{H.HVal{"_", C.MINUS(), C.NoSp{}, h}}))

def dn.h(rs: Maybe<&2, W.Dn>) -> Maybe<&2, H.H>:
  match rs:
    case Some{W.Dn{r, e, cs}}:
      Some{W.hr.h(H.hm.go(W.FUEL(), Nil{}, H.JH{e, car.env(cs, H.EmTip{})}))}
    case None{}:
      None{}

def keep.dom(z: Bool, d: Dom, r: List<&2, Dom>) -> List<&2, Dom>:
  match z:
    case True{}:
      d <> r
    case False{}:
      r

def live.of(ds: List<&2, Dom>) -> List<&2, Dom>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, r}:
      keep.dom(dom.live(d), d, live.of(r))

def dup.lay(+l: Lay, +n: U32) -> List<&2, Lay>:
  List.replicate(Lay, U32.to_nat(n), l)

def lays.width(ls: List<&2, Lay>) -> Nat:
  match ls:
    case Nil{}:
      0n
    case Con{Lay{id, ks, am, ar}, r}:
      Nat.add(List.length(&2, Ki, ks), lays.width(r))

# past WIDE words in all, a lay of more than one word is a box
def lays.cap(ls: List<&2, Lay>, +wide: Bool) -> List<&2, Lay>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{+l, r}:
      Bool.pick(Lay, Bool.and(wide, Nat.is_gt(lay.n(l), 1n)), BOX(), l) <> lays.cap(r, wide)

def ret.box(+l: Lay) -> Lay:
  Bool.pick(Lay, Nat.is_eq(lay.n(l), 0n), BOX(), l)

def fn.fin(+n: U32, h: Maybe<&2, H.H>, +live: List<&2, Dom>, a: Lr, b: Lr) -> FnS:
  match a b:
    case Lr{la, +lsa, ara, sa} Lr{+lb, lsb, arb, sb}:
      +ls = lays.cap(lsa, Nat.is_gt(lays.width(lsa), U32.to_nat(WIDE())))
      FnS{Fn{n, h, live, U32.from_nat(List.length(&2, Lay, ls)), ls, ret.box(lb)}, sb}

def fn.lays.at(ffi: Bool, +bk: Bk, +n: U32, h: Maybe<&2, H.H>, +live: List<&2, Dom>, +T: H.H, st: St) -> FnS:
  match ffi:
    case True{}:
      +nl = (U32.from_nat(List.length(&2, Dom, live)) + 1 : U32)
      FnS{Fn{n, h, live, nl, dup.lay(BOX(), nl), BOX()}, st}
    case False{}:
      +a = lay.go(4294967295n, bk, LjL{doms.As(live)}, st)
      fn.fin(n, h, live, a, lay.go(4294967295n, bk, LjA{tele.fill(bk.w(bk), T, List.replicate(H.H, U32.to_nat(n), DUMMY()))}, lr.st(a)))

# fun_of's lays: a foreign def's are boxes (one more than its live
# parameters), another's its live parameters' and its return's
def fn.lays(+bk: Bk, +n: U32, h: Maybe<&2, H.H>, +doms: List<&2, Dom>, +ffi: Bool, +T: H.H, st: St) -> FnS:
  fn.lays.at(ffi, bk, n, h, live.of(List.take(&2, Dom, doms, U32.to_nat(n))), T, st)

def fn.raised(+bk: Bk, +n: U32, +doms: List<&2, Dom>, +ffi: Bool, +T: H.H, h: H.H, r: Ra) -> FnS:
  match r:
    case Ra{+k, st}:
      fn.lays(bk, (n + U32.min(k, (U32.from_nat(List.length(&2, Dom, doms)) - n : U32)) : U32), Some{h}, doms, ffi, T, st)

def fn.body(+bk: Bk, +n: U32, +doms: List<&2, Dom>, +ffi: Bool, +T: H.H, h: Maybe<&2, H.H>, st: St) -> FnS:
  match h st:
    case None{} st:
      fn.lays(bk, n, None{}, doms, ffi, T, st)
    case Some{t} St{pn, +tg, lid, os, fs, ls, nd, um}:
      +r = rt.one(t, tg)
      +b = hs.head(hs.hs(r))
      fn.raised(bk, n, doms, ffi, T, b, def.raise(4294967295n, bk, cf.strip(b), (BIAS() + n : U32), St{pn, hs.n(r), lid, os, fs, ls, nd, um}))

def fn.new(+bk: Bk, t: W.Td, st: St) -> FnS:
  match t:
    case W.TdDef{+n, x, +T, v, b, u, +ffi, l, rs}:
      fn.body(bk, n, tu.doms(tele.unbind(bk.w(bk), T)), ffi, T, dn.h(rs), st)
    case _:
      FnS{Fn{0, None{}, Nil{}, 2, [BOX(), BOX()], BOX()}, st}

def fn.store(+k: String, +r: FnS) -> FnS:
  match r:
    case FnS{+f, St{pn, tg, lid, os, fs, ls, nd, um}}:
      FnS{f, St{pn, tg, lid, os, Map.set(&2, Fn, fs, k, f), ls, nd, um}}

def fn.hit(+bk: Bk, +k: String, m: Maybe<&2, Fn>, st: St) -> FnS:
  match m:
    case Some{f}:
      FnS{f, st}
    case None{}:
      fn.store(k, fn.new(bk, bk.td(bk, k), st))

# fun_of(k), once per file
def fun.of(+bk: Bk, +k: String, st: St) -> FnS:
  match st:
    case St{pn, tg, lid, os, +fs, ls, nd, um}:
      fn.hit(bk, k, C.mp.find(Fn, fs, k), St{pn, tg, lid, os, fs, ls, nd, um})

# Spines
# ------

def CLO() -> String:
  "Clo~apply"

# term_spine's answer: the head before forcing (h), the head (t), every
# argument, the live ones, the callee k (a def, Clo~apply or none), its
# bang, and the call's arguments (xs)
type Sp is Data:
  Sp{h: H.H, t: H.H, all: List<&2, H.H>, args: List<&2, H.H>, live: List<&2, Bool>, k: Maybe<&2, String>, b: Bool, xs: List<&2, H.H>}

type SpS is Data:
  SpS{sp: Sp, st: St}

def sps.sp(+r: SpS) -> Sp:
  match r:
    case SpS{sp, st}:
      sp

def sps.st(+r: SpS) -> St:
  match r:
    case SpS{sp, st}:
      st

def sp.k(+s: Sp) -> Maybe<&2, String>:
  match s:
    case Sp{h, t, all, args, live, k, b, xs}:
      k

def sp.b(+s: Sp) -> Bool:
  match s:
    case Sp{h, t, all, args, live, k, b, xs}:
      b

def sp.h(+s: Sp) -> H.H:
  match s:
    case Sp{h, t, all, args, live, k, b, xs}:
      h

def sp.args(+s: Sp) -> List<&2, H.H>:
  match s:
    case Sp{h, t, all, args, live, k, b, xs}:
      args

# the App nodes from the head out (innermost first), and the head
type Uw is Data:
  Uw{h: H.H, c: H.H, apps: List<&2, H.H>}

def sp.unwind(fuel: Nat, h: H.H, c: H.H, apps: List<&2, H.H>) -> Uw:
  match fuel c:
    case 0n c:
      Uw{h, c, apps}
    case 1n+f H.HApp{+a, x, s}:
      sp.unwind(f, a, cf.force(a), H.HApp{a, x, s} <> apps)
    case 1n+f H.HAnn{x, T, s}:
      sp.unwind(f, h, cf.force(x), apps)
    case _ c:
      Uw{h, c, apps}

def app.x(a: H.H) -> H.H:
  match a:
    case H.HApp{f, x, s}:
      x
    case a:
      a

def apps.xs(apps: List<&2, H.H>) -> List<&2, H.H>:
  match apps:
    case Nil{}:
      Nil{}
    case Con{a, r}:
      app.x(a) <> apps.xs(r)

def apps.live(apps: List<&2, H.H>, qs: List<&2, Dom>) -> List<&2, Bool>:
  match apps qs:
    case Nil{} _:
      Nil{}
    case Con{a, r} Nil{}:
      True{} <> apps.live(r, Nil{})
    case Con{a, r} Con{d, e}:
      dom.live(d) <> apps.live(r, e)

def args.of(xs: List<&2, H.H>, lv: List<&2, Bool>) -> List<&2, H.H>:
  match xs lv:
    case Con{x, r} Con{z, e}:
      keep.if(z, x, args.of(r, e))
    case _ _:
      Nil{}

# the App of the last live argument, as [its f, its x]
def app.fx(a: H.H) -> List<&2, H.H>:
  match a:
    case H.HApp{f, x, s}:
      [f, x]
    case a:
      Nil{}

def last.live(apps: List<&2, H.H>, lv: List<&2, Bool>, acc: Maybe<&2, H.H>) -> List<&2, H.H>:
  match apps lv:
    case Con{a, r} Con{True{}, e}:
      last.live(r, e, Some{a})
    case Con{a, r} Con{False{}, e}:
      last.live(r, e, acc)
    case _ _:
      app.fx(Maybe.default(&2, H.H, acc, H.HEfq{C.NoSp{}}))

# the head's type: its def's, else its annotation's
def head.T(t: W.Td, h: H.H) -> Maybe<&2, H.H>:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      Some{T}
    case _:
      ty.ann(h)

def head.qs(+bk: Bk, T: Maybe<&2, H.H>, z: Bool) -> List<&2, Dom>:
  match T z:
    case Some{A} False{}:
      tu.doms(tele.unbind(bk.w(bk), A))
    case _ _:
      Nil{}

# the head as a callee: a Ref to a def that runs and is no intrinsic
def head.def(+bk: Bk, c: H.H) -> Maybe<&2, String>:
  match c:
    case H.HRef{+k, s, b}:
      Bool.pick(Maybe<&2, String>, Bool.and(Bool.not(intr.of(bk, k)), td.runs(bk.td(bk, k))), Some{k}, None{})
    case _:
      None{}

def head.bang(c: H.H) -> Bool:
  match c:
    case H.HRef{k, s, b}:
      b
    case _:
      False{}

def is.ref(c: H.H) -> Bool:
  match c:
    case H.HRef{k, s, b}:
      True{}
    case _:
      False{}

def head.name(c: H.H) -> String:
  match c:
    case H.HRef{k, s, b}:
      k
    case _:
      ""

# the callee once the def's lays are known (need)
def sp.pick(dk: Maybe<&2, String>, +need: U32, +nargs: U32, +ref: Bool, +bang: Bool, +fx: List<&2, H.H>, +args: List<&2, H.H>) -> Maybe<&2, String> & Bool & List<&2, H.H>:
  match dk:
    case Some{+k}:
      Bool.pick(Maybe<&2, String> & Bool & List<&2, H.H>, U32.is_eq(nargs, need), (Some{k}, (bang, args)), Bool.pick(Maybe<&2, String> & Bool & List<&2, H.H>, U32.is_gt(nargs, need), (Some{CLO()}, (False{}, fx)), (None{}, (False{}, args))))
    case None{}:
      Bool.pick(Maybe<&2, String> & Bool & List<&2, H.H>, Bool.and(U32.is_gt(nargs, 0), Bool.not(ref)), (Some{CLO()}, (False{}, fx)), (None{}, (False{}, args)))

def sp.fin(h: H.H, c: H.H, all: List<&2, H.H>, args: List<&2, H.H>, live: List<&2, Bool>, r: Maybe<&2, String> & Bool & List<&2, H.H>, st: St) -> SpS:
  match r:
    case (k, (b, xs)):
      SpS{Sp{h, c, all, args, live, k, b, xs}, st}

def sp.need(dk: Maybe<&2, String>, r: FnS) -> U32:
  match dk:
    case Some{k}:
      fn.nl(fns.f(r))
    case None{}:
      0

def sp.st(dk: Maybe<&2, String>, r: FnS, st: St) -> St:
  match dk:
    case Some{k}:
      fns.st(r)
    case None{}:
      st

def sp.of(+bk: Bk, u: Uw, +st: St) -> SpS:
  match u:
    case Uw{+h, +c, +apps}:
      +lv = apps.live(apps, head.qs(bk, head.T(bk.td(bk, head.name(c)), h), List.is_empty(&2, H.H, apps)))
      +all = apps.xs(apps)
      +args = args.of(all, lv)
      +dk = head.def(bk, c)
      +fr = fun.of(bk, Maybe.default(&2, String, dk, ""), st)
      sp.fin(h, c, all, args, lv, sp.pick(dk, sp.need(dk, fr), U32.from_nat(List.length(&2, H.H, args)), is.ref(c), head.bang(c), last.live(apps, lv, None{}), args), sp.st(dk, fr, st))

# term_spine
def term.spine(+bk: Bk, +tm: H.H, st: St) -> SpS:
  sp.of(bk, sp.unwind(4294967295n, tm, cf.force(tm), Nil{}), st)

# Uses
# ----

# term_uses: how many times each variable (by its number) is used, a match
# taking the most of its arms; a binder's own probes count 0 past it
type Us is Data:
  Us{m: Map<&2, U32>, st: St}

def us.m(+r: Us) -> Map<&2, U32>:
  match r:
    case Us{m, st}:
      m

def us.st(+r: Us) -> St:
  match r:
    case Us{m, st}:
      st

def us.add(o: Maybe<&2, U32>, +y: U32, +mx: Bool) -> U32:
  match o:
    case None{}:
      y
    case Some{+x}:
      Bool.pick(U32, mx, Bool.pick(U32, U32.is_gt(x, y), x, y), (x + y : U32))

def us.one(+a: Map<&2, U32>, +k: String, v: Maybe<&2, U32>, +mx: Bool) -> Map<&2, U32>:
  match v:
    case None{}:
      a
    case Some{+y}:
      Map.set(&2, U32, a, k, us.add(C.mp.find(U32, a, k), y, mx))

def us.put(ks: List<&2, String>, a: Map<&2, U32>, +b: Map<&2, U32>, +mx: Bool) -> Map<&2, U32>:
  match ks:
    case Nil{}:
      a
    case Con{+k, r}:
      us.put(r, us.one(a, k, C.mp.find(U32, b, k), mx), b, mx)

# pmap_union(a, b, add)
def us.join(a: Map<&2, U32>, +b: Map<&2, U32>, +mx: Bool) -> Map<&2, U32>:
  us.put(Map.keys(&2, U32, b), a, b, mx)

def var.i(p: H.H) -> U32:
  match p:
    case H.HVar{k, i, s}:
      i
    case _:
      0

def us.zero(ps: List<&2, H.H>, m: Map<&2, U32>) -> Map<&2, U32>:
  match ps:
    case Nil{}:
      m
    case Con{p, r}:
      us.zero(r, Map.set(&2, U32, m, U32.show(var.i(p)), 0))

# let_live: whether each probe is used in the body
def live.flags(ps: List<&2, H.H>, +m: Map<&2, U32>) -> List<&2, Bool>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, r}:
      U32.is_gt(C.mp.get(U32, 0, m, U32.show(var.i(p))), 0) <> live.flags(r, m)

def ctr.kids.at(z: Bool, +bk: Bk, +k: String, x: List<&2, H.H>) -> List<&2, H.H>:
  match z:
    case True{}:
      Nil{}
    case False{}:
      ctr.flds(bk, k, x)

# a constructor's parts: none for a constant, else its live fields
def ctr.kids(+bk: Bk, +k: String, +x: List<&2, H.H>, s: C.Sp) -> List<&2, H.H>:
  ctr.kids.at(cf.const(H.HCtr{k, x, s}), bk, k, x)

type UmR is Data:
  UmR{hit: Maybe<&2, Map<&2, U32>>, st: St}

type Uj is Data:
  UjT{t: H.H}
  UjF{s: H.H}
  UjL{ts: List<&2, H.H>, mx: Bool}
  UjM{key: String, r: UmR, s: H.H}

def us.nil(st: St) -> Us:
  Us{Map.new(&2, U32), st}

# term_uses's memo (comp.ts's FL.uses, keyed by the term object): here a
# tagged binder's uses, by its tag (a binder's identity, as FL.opens's
# key); an untagged one (key "") is not kept
def um.key(+i: U32) -> String:
  Bool.pick(String, U32.is_ge(i, TAG()), U32.show(i), "")

def um.get(+key: String, st: St) -> UmR:
  match st:
    case St{pn, tg, lid, os, fs, ls, nd, +um}:
      UmR{C.mp.find(Map<&2, U32>, um, key), St{pn, tg, lid, os, fs, ls, nd, um}}

def um.put(none: Bool, +key: String, v: Map<&2, U32>, st: St) -> St:
  match none st:
    case True{} _:
      st
    case False{} St{pn, tg, lid, os, fs, ls, nd, um}:
      St{pn, tg, lid, os, fs, ls, nd, Map.set(&2, Map<&2, U32>, um, key, v)}

def um.keep(+key: String, +m: Map<&2, U32>, st: St) -> Us:
  Us{m, um.put(String.is_empty(key), key, m, st)}

# (the state rides in UjM's r, so uses.go's st there is a blank one)
def uses.go(+fuel: Nat, +bk: Bk, j: Uj, st: St) -> Us:
  match fuel j:
    case 0n _:
      us.nil(st)
    case 1n+f UjT{t}:
      uses.go(f, bk, UjF{cf.force(t)}, st)
    case 1n+f UjL{Nil{}, mx}:
      us.nil(st)
    case 1n+f UjL{Con{t, r}, +mx}:
      +a = uses.go(f, bk, UjT{t}, st)
      +b = uses.go(f, bk, UjL{r, mx}, us.st(a))
      Us{us.join(us.m(a), us.m(b), mx), us.st(b)}
    case 1n+f UjF{H.HVar{k, +i, z}}:
      Us{Map.set(&2, U32, Map.new(&2, U32), U32.show(i), 1), st}
    case 1n+f UjF{H.HLam{k, +i, cl, z, q}}:
      +key = um.key(i)
      uses.go(f, bk, UjM{key, um.get(key, st), H.HLam{k, i, cl, z, q}}, fl.st0())
    case 1n+f UjF{H.HLet{+bs, cl, z}}:
      +key = um.key(hb.tag(bs))
      uses.go(f, bk, UjM{key, um.get(key, st), H.HLet{bs, cl, z}}, fl.st0())
    case 1n+f UjM{key, UmR{Some{m}, st2}, s}:
      Us{m, st2}
    case 1n+f UjM{+key, UmR{None{}, st2}, H.HLam{k, i, cl, z, q}}:
      +o = term.open(bk, H.HLam{k, i, cl, z, q}, st2)
      +u = uses.go(f, bk, UjT{op.b(ops.o(o))}, ops.st(o))
      um.keep(key, us.zero(op.ps(ops.o(o)), us.m(u)), us.st(u))
    case 1n+f UjM{+key, UmR{None{}, st2}, H.HLet{+bs, cl, z}}:
      +o = term.open(bk, H.HLet{bs, cl, z}, st2)
      +u = uses.go(f, bk, UjT{op.b(ops.o(o))}, ops.st(o))
      +v = uses.go(f, bk, UjL{args.of(hb.vals(bs), live.flags(op.ps(ops.o(o)), us.m(u))), False{}}, us.st(u))
      um.keep(key, us.zero(op.ps(ops.o(o)), us.join(us.m(v), us.m(u), False{})), us.st(v))
    case 1n+f UjM{key, UmR{None{}, st2}, s}:
      us.nil(st2)
    case 1n+f UjF{H.HApp{g, x, z}}:
      +p = term.spine(bk, H.HApp{g, x, z}, st)
      uses.go(f, bk, UjL{sp.h(sps.sp(p)) <> sp.args(sps.sp(p)), False{}}, sps.st(p))
    case 1n+f UjF{H.HAnn{x, T, z}}:
      uses.go(f, bk, UjT{x}, st)
    case 1n+f UjF{H.HCtr{+k, +x, z}}:
      uses.go(f, bk, UjL{ctr.kids(bk, k, x, z), False{}}, st)
    case 1n+f UjF{H.HMat{k, h, m, z}}:
      uses.go(f, bk, UjL{[h, m], True{}}, st)
    case 1n+f UjF{H.HRwt{e, p, g, z}}:
      uses.go(f, bk, UjT{g}, st)
    case 1n+f UjF{s}:
      us.nil(st)

def term.uses(+bk: Bk, t: H.H, st: St) -> Us:
  uses.go(4294967295n, bk, UjT{t}, st)

# Kids
# ----

# term_kids: the parts term_any and the emitter walk (a let's live values
# and body, a spine's head and live arguments, ...)
type Kd is Data:
  Kd{ts: List<&2, H.H>, st: St}

def kd.ts(+r: Kd) -> List<&2, H.H>:
  match r:
    case Kd{ts, st}:
      ts

def kd.st(+r: Kd) -> St:
  match r:
    case Kd{ts, st}:
      st

def let.kids(+bs: List<&2, H.H>, +o: OpS, u: Us) -> Kd:
  match u:
    case Us{+m, st}:
      Kd{List.append(&2, H.H, args.of(bs, live.flags(op.ps(ops.o(o)), m)), [op.b(ops.o(o))]), st}

def kids.of(+bk: Bk, s: H.H, st: St) -> Kd:
  match s:
    case H.HLet{+bs, cl, z}:
      +o = term.open(bk, H.HLet{bs, cl, z}, st)
      let.kids(hb.vals(bs), o, term.uses(bk, op.b(ops.o(o)), ops.st(o)))
    case H.HApp{g, x, z}:
      +p = term.spine(bk, H.HApp{g, x, z}, st)
      Kd{sp.h(sps.sp(p)) <> sp.args(sps.sp(p)), sps.st(p)}
    case H.HAnn{x, T, z}:
      Kd{[x], st}
    case H.HLam{k, i, cl, z, q}:
      +o = term.open(bk, H.HLam{k, i, cl, z, q}, st)
      Kd{[op.b(ops.o(o))], ops.st(o)}
    case H.HCtr{+k, +x, z}:
      Kd{ctr.kids(bk, k, x, z), st}
    case H.HMat{k, h, m, z}:
      Kd{[h, m], st}
    case H.HRwt{e, p, g, z}:
      Kd{[g], st}
    case s:
      Kd{Nil{}, st}

# The file
# --------

# an ordered set (a JS Set): its keys, newest first, and their map
type Os is Data:
  Os{ks: List<&2, String>, m: Map<&2, Bool>}

def os.new() -> Os:
  Os{Nil{}, Map.new(&2, Bool)}

def os.has(+o: Os, +k: String) -> Bool:
  match o:
    case Os{ks, m}:
      C.mp.has(Bool, m, k)

def os.add.at(z: Bool, +k: String, o: Os) -> Os:
  match z o:
    case True{} o:
      o
    case False{} Os{ks, m}:
      Os{k <> ks, Map.set(&2, Bool, m, k, True{})}

def os.add(+o: Os, +k: String) -> Os:
  os.add.at(os.has(o, k), k, o)

def os.list(o: Os) -> List<&2, String>:
  match o:
    case Os{ks, m}:
      List.reverse(&2, String, ks)

# a counter (a JS Map of numbers): its keys, newest first, and their counts
type Oc is Data:
  Oc{ks: List<&2, String>, m: Map<&2, U32>}

def oc.inc.at(o: Maybe<&2, U32>, +k: String, ks: List<&2, String>, m: Map<&2, U32>) -> Oc:
  match o:
    case None{}:
      Oc{k <> ks, Map.set(&2, U32, m, k, 1)}
    case Some{+n}:
      Oc{ks, Map.set(&2, U32, m, k, (n + 1 : U32))}

def oc.inc(o: Oc, +k: String) -> Oc:
  match o:
    case Oc{ks, +m}:
      oc.inc.at(C.mp.find(U32, m, k), k, ks, m)

# Effect sources
# --------------

# FL.effs (each source read, in order: its path, namespace and text, newest
# first; em: each path's namespace), FL.fids, and the first die
type Ex is Data:
  Ex{path: String, m: String, src: List<&2, U32>}

type Fx is Data:
  Fx{effs: List<&2, Ex>, em: Map<&2, String>, fids: Os, err: Maybe<&2, String>}

def fx.new() -> Fx:
  Fx{Nil{}, Map.new(&2, String), os.new(), None{}}

# raw.replace(/\\[ \t]*(\r\n?|\n)/g, ""): a line continuation goes
def cont.after(xs: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match xs:
    case Con{32, t}:
      cont.after(t)
    case Con{9, t}:
      cont.after(t)
    case Con{13, Con{10, t}}:
      Some{t}
    case Con{13, t}:
      Some{t}
    case Con{10, t}:
      Some{t}
    case _:
      None{}

type Cj is Data:
  Cj{keep: Bool, rest: List<&2, U32>}

def cj.of(m: Maybe<&2, List<&2, U32>>, r: List<&2, U32>) -> Cj:
  match m:
    case Some{t}:
      Cj{False{}, t}
    case None{}:
      Cj{True{}, r}

def cj.rest(+c: Cj) -> List<&2, U32>:
  match c:
    case Cj{k, r}:
      r

def cj.acc(+c: Cj, acc: List<&2, U32>) -> List<&2, U32>:
  match c:
    case Cj{True{}, r}:
      92 <> acc
    case Cj{False{}, r}:
      acc

def c.join(fuel: Nat, xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match fuel xs:
    case 0n _:
      List.reverse(&2, U32, acc)
    case _ Nil{}:
      List.reverse(&2, U32, acc)
    case 1n+f Con{92, +r}:
      +s = cj.of(cont.after(r), r)
      c.join(f, cj.rest(s), cj.acc(s, acc))
    case 1n+f Con{c, r}:
      c.join(f, r, c <> acc)

# c_ids's scan (ID_C): comments, strings and char and template literals are
# skipped whole; CID(k) and FID(k) not after an identifier character
type Id is Data:
  Id{cid: Bool, k: String}

def is.alnum(+c: U32) -> Bool:
  Bool.or(Bool.or(Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57)), Bool.and(U32.is_ge(c, 65), U32.is_le(c, 90))), Bool.or(Bool.and(U32.is_ge(c, 97), U32.is_le(c, 122)), U32.is_eq(c, 95)))

# [$\u200c\u200d\p{ID_Continue}] (a byte past ASCII counts as one)
def is.idc(+c: U32) -> Bool:
  Bool.or(Bool.or(is.alnum(c), U32.is_eq(c, 36)), U32.is_ge(c, 128))

# [\w./~-]
def is.keyc(+c: U32) -> Bool:
  Bool.or(is.alnum(c), Bool.or(Bool.or(U32.is_eq(c, 46), U32.is_eq(c, 47)), Bool.or(U32.is_eq(c, 126), U32.is_eq(c, 45))))

type Sx is Data:
  Sx{rest: List<&2, U32>, prev: U32, id: Maybe<&2, Id>}

def sx.rest(+s: Sx) -> List<&2, U32>:
  match s:
    case Sx{r, p, i}:
      r

def sx.prev(+s: Sx) -> U32:
  match s:
    case Sx{r, p, i}:
      p

def sx.acc(+s: Sx, acc: List<&2, Id>) -> List<&2, Id>:
  match s:
    case Sx{r, p, Some{i}}:
      i <> acc
    case Sx{r, p, None{}}:
      acc

# //[^\r\n]*: the rest from the line's end, and the comment's last char
def line.skip(xs: List<&2, U32>, +last: U32) -> Sx:
  match xs:
    case Con{10, t}:
      Sx{Con{10, t}, last, None{}}
    case Con{13, t}:
      Sx{Con{13, t}, last, None{}}
    case Con{+c, t}:
      line.skip(t, c)
    case Nil{}:
      Sx{Nil{}, last, None{}}

# /\*[^]*?\*/: the rest after the first */
def block.find(xs: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match xs:
    case Con{42, Con{47, t}}:
      Some{t}
    case Con{c, t}:
      block.find(t)
    case Nil{}:
      None{}

# a quoted literal: an escape takes any char; a raw newline ends it unless
# nl (a template); the rest after the closing quote
# the head's class: 0 a plain char, 1 the closing quote, 2 a raw newline
# (no template) or the end, 3 an escape
def str.cls(xs: List<&2, U32>, +q: U32, +nl: Bool) -> U32:
  match xs:
    case Nil{}:
      2
    case Con{92, t}:
      3
    case Con{+c, t}:
      Bool.pick(U32, U32.is_eq(c, q), 1, Bool.pick(U32, Bool.and(U32.is_eq(c, 10), Bool.not(nl)), 2, 0))

def str.go(fuel: Nat, k: U32, xs: List<&2, U32>, +q: U32, +nl: Bool) -> Maybe<&2, List<&2, U32>>:
  match fuel k xs:
    case 0n _ _:
      None{}
    case 1n+f 1 Con{c, t}:
      Some{t}
    case 1n+f 0 Con{c, +t}:
      str.go(f, str.cls(t, q, nl), t, q, nl)
    case 1n+f 3 Con{c, Con{d, +t}}:
      str.go(f, str.cls(t, q, nl), t, q, nl)
    case _ _ _:
      None{}

def str.find(+xs: List<&2, U32>, +q: U32, +nl: Bool) -> Maybe<&2, List<&2, U32>>:
  str.go(4294967295n, str.cls(xs, q, nl), xs, q, nl)

# a skipped token, or the char c as it is
def sx.or(m: Maybe<&2, List<&2, U32>>, +last: U32, +c: U32, r: List<&2, U32>) -> Sx:
  match m:
    case Some{t}:
      Sx{t, last, None{}}
    case None{}:
      Sx{r, c, None{}}

# [\w./~-]+ then ")"
def key.cls(xs: List<&2, U32>) -> Bool:
  match xs:
    case Con{+c, t}:
      is.keyc(c)
    case Nil{}:
      False{}

def key.go(fuel: Nat, z: Bool, xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32> & List<&2, U32>:
  match fuel z xs:
    case 1n+f True{} Con{c, +t}:
      key.go(f, key.cls(t), t, c <> acc)
    case _ _ xs:
      (List.reverse(&2, U32, acc), xs)

def id.fin(+cid: Bool, kr: List<&2, U32> & List<&2, U32>, r: List<&2, U32>, +c: U32) -> Sx:
  match kr:
    case (Con{k, ks}, Con{41, t}):
      Sx{t, 41, Some{Id{cid, T.str.cps(Con{k, ks})}}}
    case _:
      Sx{r, c, None{}}

# after C or F (c), not after an identifier char: ID( key )
def id.try(+cid: Bool, +c: U32, +r: List<&2, U32>) -> Sx:
  match r:
    case Con{73, Con{68, Con{40, t}}}:
      id.fin(cid, key.go(4294967295n, key.cls(t), t, Nil{}), r, c)
    case _:
      Sx{r, c, None{}}

def sc.slash(+c: U32, +r: List<&2, U32>) -> Sx:
  match r:
    case Con{47, t}:
      line.skip(t, 47)
    case Con{42, t}:
      sx.or(block.find(t), 47, c, r)
    case _:
      Sx{r, c, None{}}

def sc.step(+c: U32, +r: List<&2, U32>, +prev: U32) -> Sx:
  match c:
    case 47:
      sc.slash(c, r)
    case 34:
      sx.or(str.find(r, 34, False{}), 34, c, r)
    case 39:
      sx.or(str.find(r, 39, False{}), 39, c, r)
    case 96:
      sx.or(str.find(r, 96, True{}), 96, c, r)
    case 67:
      Bool.pick(Sx, is.idc(prev), Sx{r, c, None{}}, id.try(True{}, c, r))
    case 70:
      Bool.pick(Sx, is.idc(prev), Sx{r, c, None{}}, id.try(False{}, c, r))
    case _:
      Sx{r, c, None{}}

def ids.go(fuel: Nat, xs: List<&2, U32>, +prev: U32, acc: List<&2, Id>) -> List<&2, Id>:
  match fuel xs:
    case 0n _:
      List.reverse(&2, Id, acc)
    case _ Nil{}:
      List.reverse(&2, Id, acc)
    case 1n+f Con{+c, +r}:
      +s = sc.step(c, r, prev)
      ids.go(f, sx.rest(s), sx.prev(s), sx.acc(s, acc))

def ids.of(xs: List<&2, U32>) -> List<&2, Id>:
  ids.go(4294967295n, xs, 10, Nil{})

# file_book's tables: FL.srcs (the order added, the deps of a flat def), the
# srcs not visited yet (a queue: front, and back reversed), FL.bangs and
# FL.sites
type Fb is Data:
  Fb{srcs: Os, deps: Map<&2, List<&2, String>>, fr: List<&2, String>, bq: List<&2, String>, bangs: Os, sites: Oc, fx: Fx}

def fb.new() -> Fb:
  Fb{os.new(), Map.new(&2, List<&2, String>), Nil{}, Nil{}, os.new(), Oc{Nil{}, Map.new(&2, U32)}, fx.new()}

def fb.src.at(z: Bool, +k: String, fb: Fb) -> Fb:
  match z fb:
    case True{} fb:
      fb
    case False{} Fb{srcs, deps, fr, bq, bangs, sites, fx}:
      Fb{os.add(srcs, k), deps, fr, k <> bq, bangs, sites, fx}

# src_add
def fb.src(+k: String, fb: Fb) -> Fb:
  match fb:
    case Fb{+srcs, deps, fr, bq, bangs, sites, fx}:
      fb.src.at(os.has(srcs, k), k, Fb{srcs, deps, fr, bq, bangs, sites, fx})

def fb.srcs(ks: List<&2, String>, fb: Fb) -> Fb:
  match ks:
    case Nil{}:
      fb
    case Con{+k, r}:
      fb.srcs(r, fb.src(k, fb))

def fb.bang(z: Bool, +k: String, fb: Fb) -> Fb:
  match z fb:
    case True{} Fb{srcs, deps, fr, bq, bangs, sites, fx}:
      Fb{srcs, deps, fr, bq, os.add(bangs, k), sites, fx}
    case False{} fb:
      fb

def fb.site.at(+k: String, fb: Fb) -> Fb:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, fx}:
      Fb{srcs, deps, fr, bq, bangs, oc.inc(sites, k), fx}

def fb.site(z: Bool, +k: String, fb: Fb) -> Fb:
  match z:
    case True{}:
      fb.site.at(k, fb.src(k, fb))
    case False{}:
      fb

# term_any's callback on a Ref: a bang call, and a src with a site unless an
# intrinsic answers it
def fb.ref(+bk: Bk, s: H.H, fb: Fb) -> Fb:
  match s:
    case H.HRef{+k, z, b}:
      fb.site(Bool.not(intr.of(bk, k)), k, fb.bang(b, k, fb))
    case _:
      fb

# Effect sources, read (effect_src)
# ---------------------------------

def fb.fx(fb: Fb, f: Fx) -> Fb:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, x}:
      Fb{srcs, deps, fr, bq, bangs, sites, f}

def fx.die(m: String, f: Fx) -> Fx:
  match f:
    case Fx{effs, em, fids, None{}}:
      Fx{effs, em, fids, Some{m}}
    case f:
      f

# die(m): the first one is compile_book's answer
def fb.die(m: String, fb: Fb) -> Fb:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, x}:
      Fb{srcs, deps, fr, bq, bangs, sites, fx.die(m, x)}

def fx.fid(+k: String, f: Fx) -> Fx:
  match f:
    case Fx{effs, em, fids, e}:
      Fx{effs, em, os.add(fids, k), e}

def fb.fid(+k: String, fb: Fb) -> Fb:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, x}:
      Fb{srcs, deps, fr, bq, bangs, sites, fx.fid(k, x)}

# what c_ids's use does with an id it resolved
def eff.cid(c: Maybe<&2, W.Cr>, fb: Fb) -> Fb:
  match c:
    case Some{W.Cr{k, n, T, +f}}:
      fb.src(f, fb)
    case None{}:
      fb

def eff.fid(z: Bool, +q: String, fb: Fb) -> Fb:
  match z:
    case True{}:
      fb.fid(q, fb.src(q, fb))
    case False{}:
      fb

def eff.one(+bk: Bk, q: Maybe<&2, String>, cid: Bool, fb: Fb) -> Fb:
  match q cid:
    case None{} _:
      fb
    case Some{+k} True{}:
      eff.cid(bk.cr(bk, k), fb)
    case Some{+k} False{}:
      eff.fid(td.runs(bk.td(bk, k)), k, fb)

def bk.names(+bk: Bk, +k: String) -> Bool:
  Bool.or(bk.is_ctr(bk, k), td.has(bk.td(bk, k)))

# [m === "" ? k : m + ":" + k, k].find(q => q in ctrs || q in tlds)
def eff.q(+bk: Bk, +m: String, +k: String) -> Maybe<&2, String>:
  +a = Bool.pick(String, String.is_empty(m), k, m ++ ":" ++ k)
  Bool.pick(Maybe<&2, String>, bk.names(bk, a), Some{a}, Bool.pick(Maybe<&2, String>, bk.names(bk, k), Some{k}, None{}))

def eff.use(+bk: Bk, +m: String, ids: List<&2, Id>, fb: Fb) -> Fb:
  match ids:
    case Nil{}:
      fb
    case Con{Id{cid, +k}, r}:
      eff.use(bk, m, r, eff.one(bk, eff.q(bk, m, k), cid, fb))

def fx.read(+path: String, +m: String, +src: List<&2, U32>, f: Fx) -> Fx:
  match f:
    case Fx{effs, em, fids, e}:
      Fx{Ex{path, m, src} <> effs, Map.set(&2, String, em, path, m), fids, e}

def eff.new(+bk: Bk, +path: String, +m: String, src: Maybe<&2, List<&2, U32>>, fb: Fb) -> Fb:
  match src fb:
    case None{} fb:
      fb.die("bendbis: cannot read " ++ path, fb)
    case Some{raw} Fb{srcs, deps, fr, bq, bangs, sites, x}:
      +s = c.join(4294967295n, raw, Nil{})
      eff.use(bk, m, ids.of(s), Fb{srcs, deps, fr, bq, bangs, sites, fx.read(path, m, s, x)})

def eff.seen(seen: Maybe<&2, String>, +bk: Bk, +path: String, +m: String, src: Maybe<&2, List<&2, U32>>, +fb: Fb) -> Fb:
  match seen:
    case Some{+m0}:
      Bool.pick(Fb, String.eq(m0, m), fb, fb.die(path ++ " is imported from two namespaces, '" ++ m0 ++ "' and '" ++ m ++ "'", fb))
    case None{}:
      eff.new(bk, path, m, src, fb)

def fb.em(+fb: Fb, +path: String) -> Maybe<&2, String>:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, Fx{effs, em, fids, e}}:
      C.mp.find(String, em, path)

def eff.at(+bk: Bk, +d: String, e: Maybe<&2, Ef>, +fb: Fb) -> Fb:
  match e:
    case None{}:
      fb.die("no .c import: " ++ S.name.key(d), fb)
    case Some{Ef{+path, +m, src}}:
      eff.seen(fb.em(fb, path), bk, path, m, src, fb)

# effect_src(d) for a foreign def d
def fb.eff(z: Bool, +bk: Bk, +d: String, +fb: Fb) -> Fb:
  match z:
    case True{}:
      eff.at(bk, d, bk.ef(bk, d), fb)
    case False{}:
      fb

# ty_srcs: each datatype a type names (no word, no Array) is a src
def is.word(+k: String) -> Bool:
  Bool.or(String.eq(k, "U32"), Bool.or(String.eq(k, "F32"), String.eq(k, "Nat")))

def ty.src.at(z: Bool, +k: String, fb: Fb) -> Fb:
  match z:
    case True{}:
      fb
    case False{}:
      fb.src(k, fb)

def ty.src(t: H.H, fb: Fb) -> Fb:
  match t:
    case H.HAdt{+k, x, r, s}:
      ty.src.at(Bool.or(is.word(k), String.eq(k, "Array")), k, fb)
    case _:
      fb

def ty.parts(+bk: Bk, t: H.H) -> List<&2, H.H>:
  match t:
    case H.HAll{q, k, i, A, cl, s}:
      [A, W.apc(bk.real(bk), cl, DUMMY())]
    case H.HLam{k, i, cl, s, q}:
      [W.apc(bk.real(bk), cl, DUMMY())]
    case H.HAdt{k, x, r, s}:
      x
    case _:
      Nil{}

def ty.srcs(+fuel: Nat, +bk: Bk, ts: List<&2, H.H>, fb: Fb) -> Fb:
  match fuel ts:
    case 0n _:
      fb
    case _ Nil{}:
      fb
    case 1n+f Con{t, r}:
      +w = ty.wnf(bk.w(bk), t)
      ty.srcs(f, bk, List.append(&2, H.H, ty.parts(bk, w), r), ty.src(w, fb))

def crs.tys(cs: List<&2, W.Cr>) -> List<&2, H.H>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{W.Cr{k, n, T, f}, r}:
      T <> crs.tys(r)

# the types ty_srcs reads for an entry: a datatype's constructors', a def's
def td.tys(t: W.Td) -> List<&2, H.H>:
  match t:
    case W.TdAdt{n, g, T, cs, b}:
      crs.tys(cs)
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      [T]
    case W.TdNo{}:
      Nil{}

# One def's walk (term_any over its body): the defs it calls (deps) and
# whether it is flat: no let of two or more, no bang call, no call to
# itself but in tail position
type Dw is Data:
  Dw{deps: Os, flat: Bool}

def dw.dep.at(z: Bool, +k: String, deps: Os) -> Os:
  match z:
    case True{}:
      deps
    case False{}:
      os.add(deps, k)

def dw.dep(k: Maybe<&2, String>, +d: String, deps: Os) -> Os:
  match k:
    case Some{+c}:
      dw.dep.at(String.eq(c, d), c, deps)
    case None{}:
      deps

def dw.bad(k: Maybe<&2, String>, +b: Bool, +d: String, +tail: Bool) -> Bool:
  match k:
    case None{}:
      False{}
    case Some{+c}:
      Bool.or(b, Bool.and(String.eq(c, d), Bool.not(tail)))

def let.multi(s: H.H) -> Bool:
  match s:
    case H.HLet{bs, cl, z}:
      Nat.is_le(2n, List.length(&2, H.HB, bs))
    case _:
      False{}

def dw.step(dw: Dw, +d: String, +s: H.H, +sp: Sp, +tail: Bool) -> Dw:
  match dw:
    case Dw{deps, +flat}:
      Dw{dw.dep(sp.k(sp), d, deps), Bool.and(flat, Bool.not(Bool.or(let.multi(s), dw.bad(sp.k(sp), sp.b(sp), d, tail))))}

type Wk is Data:
  WkT{t: H.H, tail: Bool}
  WkS{s: H.H, tail: Bool}

# a node's kind for its parts' tail flags: a let (its body), a node whose
# parts all inherit (Ann, Lam, Mat, Rwt), or other
def wk.mode(s: H.H) -> U32:
  match s:
    case H.HLet{bs, cl, z}:
      1
    case H.HAnn{x, T, z}:
      2
    case H.HLam{k, i, cl, z, q}:
      2
    case H.HMat{k, h, m, z}:
      2
    case H.HRwt{e, p, g, z}:
      2
    case _:
      0

def wk.last(r: List<&2, H.H>) -> Bool:
  match r:
    case Nil{}:
      True{}
    case _:
      False{}

def wk.tails(ks: List<&2, H.H>, +tail: Bool, +mode: U32) -> List<&2, Wk>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{x, +r}:
      WkT{x, Bool.and(tail, Bool.or(U32.is_eq(mode, 2), Bool.and(U32.is_eq(mode, 1), wk.last(r))))} <> wk.tails(r, tail, mode)

type Wr is Data:
  Wr{dw: Dw, fb: Fb, st: St}

# term_any(fun_of(d).h, ...): pre-order, left to right
def fb.walk(+fuel: Nat, +bk: Bk, +d: String, js: List<&2, Wk>, dw: Dw, fb: Fb, st: St) -> Wr:
  match fuel js:
    case 0n _:
      Wr{dw, fb, st}
    case _ Nil{}:
      Wr{dw, fb, st}
    case 1n+f Con{WkT{t, tail}, r}:
      fb.walk(f, bk, d, WkS{cf.force(t), tail} <> r, dw, fb, st)
    case 1n+f Con{WkS{+s, +tail}, r}:
      +p = term.spine(bk, s, st)
      +k = kids.of(bk, s, sps.st(p))
      fb.walk(f, bk, d, List.append(&2, Wk, wk.tails(kd.ts(k), tail, wk.mode(s)), r), dw.step(dw, d, s, sps.sp(p), tail), fb.ref(bk, s, fb), kd.st(k))

# FL.srcs.set(d, flat ? deps : null)
def fb.deps.at(z: Bool, +d: String, deps: Os, fb: Fb) -> Fb:
  match z fb:
    case True{} Fb{srcs, dm, fr, bq, bangs, sites, fx}:
      Fb{srcs, Map.set(&2, List<&2, String>, dm, d, os.list(deps)), fr, bq, bangs, sites, fx}
    case False{} fb:
      fb

def fb.walked(+d: String, r: Wr) -> Wr:
  match r:
    case Wr{Dw{deps, flat}, fb, st}:
      Wr{Dw{os.new(), True{}}, fb.deps.at(flat, d, deps, fb), st}

# the next src to visit: its name and the tables
type Fj is Data:
  FjEnd{fb: Fb}
  FjDo{d: String, done: Bool, fb: Fb}
  FjNext{fb: Fb}

def fj.take(fr: List<&2, String>, bq: List<&2, String>, srcs: Os, deps: Map<&2, List<&2, String>>, bangs: Os, sites: Oc, fx: Fx, +bk: Bk) -> Fj:
  match fr:
    case Con{+d, r}:
      +t = bk.td(bk, d)
      FjDo{d, td.done(t), fb.eff(td.foreign(t), bk, d, ty.srcs(4294967295n, bk, td.tys(t), Fb{srcs, deps, r, bq, bangs, sites, fx}))}
    case Nil{}:
      FjEnd{Fb{srcs, deps, Nil{}, bq, bangs, sites, fx}}

def fj.pop(fr: List<&2, String>, bq: List<&2, String>, srcs: Os, deps: Map<&2, List<&2, String>>, bangs: Os, sites: Oc, fx: Fx, +bk: Bk) -> Fj:
  match fr bq:
    case Con{d, r} bq:
      fj.take(Con{d, r}, bq, srcs, deps, bangs, sites, fx, bk)
    case Nil{} bq:
      fj.take(List.reverse(&2, String, bq), Nil{}, srcs, deps, bangs, sites, fx, bk)

def fj.next(+bk: Bk, fb: Fb) -> Fj:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, fx}:
      fj.pop(fr, bq, srcs, deps, bangs, sites, fx, bk)

def wr.fb(+r: Wr) -> Fb:
  match r:
    case Wr{dw, fb, st}:
      fb

def wr.st(+r: Wr) -> St:
  match r:
    case Wr{dw, fb, st}:
      st

type Fl is Data:
  Fl{fb: Fb, st: St}

# file_book's loop over FL.srcs, the ones it adds too
def fb.loop(+fuel: Nat, +bk: Bk, j: Fj, st: St) -> Fl:
  match fuel j:
    case 0n FjEnd{fb}:
      Fl{fb, st}
    case 0n FjDo{d, z, fb}:
      Fl{fb, st}
    case 0n FjNext{fb}:
      Fl{fb, st}
    case 1n+f FjEnd{fb}:
      Fl{fb, st}
    case 1n+f FjNext{fb}:
      fb.loop(f, bk, fj.next(bk, fb), st)
    case 1n+f FjDo{d, False{}, fb}:
      fb.loop(f, bk, FjNext{fb}, st)
    case 1n+f FjDo{+d, True{}, fb}:
      +g = fun.of(bk, d, st)
      +r = fb.walked(d, fb.walk(4294967295n, bk, d, [WkT{fn.h(fns.f(g)), True{}}], Dw{os.new(), True{}}, fb, fns.st(g)))
      fb.loop(f, bk, FjNext{wr.fb(r)}, wr.st(r))

def RUNTIME_ADTS() -> List<&2, String>:
  ["Sigma", "String", "Word.Con", "IO.OP", "Result", "Poll", "Maybe", "Bool", "Unit"]

# file_book(["main", ...RUNTIME_ADTS])
def file.book(+bk: Bk) -> Fl:
  fb.loop(4294967295n, bk, FjNext{fb.srcs("main" <> RUNTIME_ADTS(), fb.new())}, fl.st0())


def dump.dep(m: Maybe<&2, List<&2, String>>) -> String:
  match m:
    case Some{ds}:
      " [" ++ String.join(ds, ",") ++ "]"
    case None{}:
      " -"

def dump.srcs(ks: List<&2, String>, +dm: Map<&2, List<&2, String>>) -> String:
  match ks:
    case Nil{}:
      ""
    case Con{+k, r}:
      "src " ++ k ++ dump.dep(C.mp.find(List<&2, String>, dm, k)) ++ "\n" ++ dump.srcs(r, dm)

def dump.bangs(ks: List<&2, String>) -> String:
  match ks:
    case Nil{}:
      ""
    case Con{k, r}:
      "bang " ++ k ++ "\n" ++ dump.bangs(r)

def dump.sites(ks: List<&2, String>, +m: Map<&2, U32>) -> String:
  match ks:
    case Nil{}:
      ""
    case Con{+k, r}:
      "site " ++ k ++ " " ++ U32.show(C.mp.get(U32, 0, m, k)) ++ "\n" ++ dump.sites(r, m)

def dump.fl(r: Fl) -> String:
  match r:
    case Fl{Fb{srcs, +dm, fr, bq, bangs, Oc{sks, +sm}, fx}, st}:
      dump.srcs(os.list(srcs), dm) ++ dump.bangs(os.list(bangs)) ++ dump.sites(List.reverse(&2, String, sks), sm)

# compile_book's die, if file_book met one
def fl.err(+r: Fl) -> Maybe<&2, String>:
  match r:
    case Fl{Fb{srcs, dm, fr, bq, bangs, sites, Fx{effs, em, fids, e}}, st}:
      e

# milestone 5's lays gate: each src datatype's constructors' nodes
# (lay_node), then each live def's fun_of (n, lays, ret), in FL.srcs's order
def ki.s(k: Ki) -> String:
  match k:
    case KW{}:
      "w"
    case KD{}:
      "W"
    case KB{}:
      "b"

def ks.s(ks: List<&2, Ki>) -> String:
  match ks:
    case Nil{}:
      ""
    case Con{k, r}:
      ki.s(k) ++ ks.s(r)

type Sj is Data:
  SjL{l: Lay}
  SjA{ar: List<&2, Arm>, first: Bool}
  SjLs{ls: List<&2, Lay>, first: Bool}

def lay.s.go(+fuel: Nat, j: Sj) -> String:
  match fuel j:
    case 0n _:
      ""
    case 1n+f SjL{Lay{id, ks, True{}, ar}}:
      ks.s(ks) ++ "{" ++ lay.s.go(f, SjA{ar, True{}}) ++ "}"
    case 1n+f SjL{Lay{id, ks, False{}, ar}}:
      ks.s(ks)
    case 1n+f SjA{Nil{}, z}:
      ""
    case 1n+f SjA{Con{Arm{k, ls}, r}, z}:
      Bool.pick(String, z, "", ";") ++ k ++ ":" ++ lay.s.go(f, SjLs{ls, True{}}) ++ lay.s.go(f, SjA{r, False{}})
    case 1n+f SjLs{Nil{}, z}:
      ""
    case 1n+f SjLs{Con{l, r}, z}:
      Bool.pick(String, z, "", "|") ++ lay.s.go(f, SjL{l}) ++ lay.s.go(f, SjLs{r, False{}})

def lay.s(l: Lay) -> String:
  lay.s.go(4294967295n, SjL{l})

def lays.s(ls: List<&2, Lay>) -> String:
  lay.s.go(4294967295n, SjLs{ls, True{}})

type D2 is Data:
  D2{txt: String, st: St}

def d2.txt(+r: D2) -> String:
  match r:
    case D2{t, st}:
      t

def d2.st(+r: D2) -> St:
  match r:
    case D2{t, st}:
      st

def d2.nodes(+bk: Bk, cs: List<&2, W.Cr>, st: St) -> D2:
  match cs:
    case Nil{}:
      D2{"", st}
    case Con{W.Cr{+k, n, T, f}, r}:
      +a = lay.node(bk, k, st)
      +b = d2.nodes(bk, r, lr.st(a))
      D2{"node " ++ k ++ " " ++ lay.s(lr.l(a)) ++ "\n" ++ d2.txt(b), d2.st(b)}

def d2.srcs(+bk: Bk, ks: List<&2, String>, st: St) -> D2:
  match ks:
    case Nil{}:
      D2{"", st}
    case Con{+k, r}:
      +a = d2.nodes(bk, td.crs(bk.td(bk, k)), st)
      +b = d2.srcs(bk, r, d2.st(a))
      D2{d2.txt(a) ++ d2.txt(b), d2.st(b)}

def fn.s(+k: String, f: Fn) -> String:
  match f:
    case Fn{n, h, live, nl, lays, ret}:
      "fun " ++ k ++ " " ++ U32.show(n) ++ " " ++ lays.s(lays) ++ " -> " ++ lay.s(ret) ++ "\n"

def d2.fun(z: Bool, +bk: Bk, +k: String, st: St) -> D2:
  match z:
    case True{}:
      +a = fun.of(bk, k, st)
      D2{fn.s(k, fns.f(a)), fns.st(a)}
    case False{}:
      D2{"", st}

def d2.funs(+bk: Bk, ks: List<&2, String>, st: St) -> D2:
  match ks:
    case Nil{}:
      D2{"", st}
    case Con{+k, r}:
      +a = d2.fun(td.done(bk.td(bk, k)), bk, k, st)
      +b = d2.funs(bk, r, d2.st(a))
      D2{d2.txt(a) ++ d2.txt(b), d2.st(b)}

def dump.lays(+bk: Bk, r: Fl) -> String:
  match r:
    case Fl{Fb{+srcs, dm, fr, bq, bangs, sites, fx}, st}:
      +a = d2.srcs(bk, os.list(srcs), st)
      d2.txt(a) ++ d2.txt(d2.funs(bk, os.list(srcs), d2.st(a)))

# Emitter accessors and lower helpers
# -----------------------------------

def lay.id(+l: Lay) -> U32:
  match l:
    case Lay{id, ks, am, ar}:
      id

def lay.ks(+l: Lay) -> List<&2, Ki>:
  match l:
    case Lay{id, ks, am, ar}:
      ks

def lay.am(+l: Lay) -> Bool:
  match l:
    case Lay{id, ks, am, ar}:
      am

def lay.ar(+l: Lay) -> List<&2, Arm>:
  match l:
    case Lay{id, ks, am, ar}:
      ar

def lay.is_box(+l: Lay) -> Bool:
  U32.is_eq(lay.id(l), 3)

def arm.k(+a: Arm) -> String:
  match a:
    case Arm{k, ls}:
      k

def arm.ls(+a: Arm) -> List<&2, Lay>:
  match a:
    case Arm{k, ls}:
      ls

def arms.names(xs: List<&2, Arm>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Arm{k, ls}, r}:
      k <> arms.names(r)

def lay.arm.of(xs: List<&2, Arm>, +k: String) -> List<&2, Lay>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Arm{+ak, ls}, r}:
      Bool.pick(List<&2, Lay>, String.eq(ak, k), ls, lay.arm.of(r, k))

def ki.has_box(ks: List<&2, Ki>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{KB{}, r}:
      True{}
    case Con{x, r}:
      ki.has_box(r)

def ki.non_w32(ks: List<&2, Ki>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{KW{}, r}:
      ki.non_w32(r)
    case Con{x, r}:
      True{}

def lay.packed(+l: Lay) -> Bool:
  match l:
    case Lay{id, Nil{}, am, ar}:
      True{}
    case Lay{id, Con{KW{}, Nil{}}, am, ar}:
      True{}
    case _:
      False{}

def ki.eq(a: Ki, b: Ki) -> Bool:
  match a b:
    case KW{} KW{}:
      True{}
    case KD{} KD{}:
      True{}
    case KB{} KB{}:
      True{}
    case _ _:
      False{}

def ks.eq(a: List<&2, Ki>, b: List<&2, Ki>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, rx} Con{y, ry}:
      Bool.and(ki.eq(x, y), ks.eq(rx, ry))
    case _ _:
      False{}

type EqJ is Data:
  EqOne{a: Lay, b: Lay}
  EqHit{hit: Bool, ai: U32, bi: U32, aks: List<&2, Ki>, bks: List<&2, Ki>, aam: Bool, bam: Bool, aar: List<&2, Arm>, bar: List<&2, Arm>}
  EqChk{ok: Bool, aam: Bool, aar: List<&2, Arm>, bar: List<&2, Arm>}
  EqName{ok: Bool, als: List<&2, Lay>, bls: List<&2, Lay>, xs: List<&2, Arm>, ys: List<&2, Arm>}
  EqLs{as: List<&2, Lay>, bs: List<&2, Lay>}
  EqAr{xs: List<&2, Arm>, ys: List<&2, Arm>}

def eq.seen.hit(m: Maybe<&2, U32>, +bi: U32) -> Bool:
  match m:
    case Some{v}:
      U32.is_eq(v, bi)
    case None{}:
      False{}

def lay.eq.go(+fuel: Nat, js: List<&2, EqJ>, +seen: Map<&2, U32>) -> Bool:
  match fuel js:
    case 0n _:
      False{}
    case _ Nil{}:
      True{}
    case 1n+f Con{EqOne{Lay{+ai, aks, aam, aar}, Lay{+bi, bks, bam, bar}}, r}:
      +same_id = Bool.and(U32.is_ne(ai, 0), U32.is_eq(ai, bi))
      +hit = Bool.or(same_id, Bool.and(Bool.and(U32.is_ne(ai, 0), U32.is_ne(bi, 0)), eq.seen.hit(C.mp.find(U32, seen, U32.show(ai)), bi)))
      lay.eq.go(f, EqHit{hit, ai, bi, aks, bks, aam, bam, aar, bar} <> r, seen)
    case 1n+f Con{EqHit{True{}, ai, bi, aks, bks, aam, bam, aar, bar}, r}:
      lay.eq.go(f, r, seen)
    case 1n+f Con{EqHit{False{}, +ai, +bi, aks, bks, +aam, bam, aar, bar}, r}:
      +s2 = Bool.pick(Map<&2, U32>, Bool.and(U32.is_ne(ai, 0), U32.is_ne(bi, 0)), Map.set(&2, U32, seen, U32.show(ai), bi), seen)
      lay.eq.go(f, EqChk{Bool.and(Bool.not(Bool.xor(aam, bam)), ks.eq(aks, bks)), aam, aar, bar} <> r, s2)
    case 1n+f Con{EqChk{False{}, aam, aar, bar}, r}:
      False{}
    case 1n+f Con{EqChk{True{}, True{}, aar, bar}, r}:
      lay.eq.go(f, EqAr{aar, bar} <> r, seen)
    case 1n+f Con{EqChk{True{}, False{}, aar, bar}, r}:
      lay.eq.go(f, r, seen)
    case 1n+f Con{EqLs{Nil{}, Nil{}}, r}:
      lay.eq.go(f, r, seen)
    case 1n+f Con{EqLs{Con{a, as}, Con{b, bs}}, r}:
      lay.eq.go(f, EqOne{a, b} <> EqLs{as, bs} <> r, seen)
    case 1n+f Con{EqLs{as, bs}, r}:
      False{}
    case 1n+f Con{EqAr{Nil{}, Nil{}}, r}:
      lay.eq.go(f, r, seen)
    case 1n+f Con{EqAr{Con{Arm{ak, als}, xs}, Con{Arm{bk, bls}, ys}}, r}:
      lay.eq.go(f, EqName{String.eq(ak, bk), als, bls, xs, ys} <> r, seen)
    case 1n+f Con{EqAr{xs, ys}, r}:
      False{}
    case 1n+f Con{EqName{False{}, als, bls, xs, ys}, r}:
      False{}
    case 1n+f Con{EqName{True{}, als, bls, xs, ys}, r}:
      lay.eq.go(f, EqLs{als, bls} <> EqAr{xs, ys} <> r, seen)

def lay.eq(a: Lay, b: Lay) -> Bool:
  lay.eq.go(4294967295n, [EqOne{a, b}], Map.new(&2, U32))

def lay.el.adt(+bk: Bk, t: W.Td, A: H.H, st: St) -> Maybe<&2, Lay> & St:
  match t:
    case W.TdAdt{n, g, T, Con{W.Cr{ck, cn, cT, cf}, cs}, b}:
      +r = lay.of(bk, tu.ret(tele.unbind(bk.w(bk), cT)), st)
      (Some{lr.l(r)}, lr.st(r))
    case _:
      +r = lay.of(bk, A, st)
      (Some{lr.l(r)}, lr.st(r))

def lay.el.at(+bk: Bk, t: H.H, A: H.H, st: St) -> Maybe<&2, Lay> & St:
  match t:
    case H.HAdt{+k, x, r, s}:
      lay.el.adt(bk, bk.td(bk, k), A, st)
    case t:
      (Bool.pick(Maybe<&2, Lay>, str.in(["All", "Eql", "Typ", "Qnt"], h.tag(t)), Some{BOX()}, None{}), st)

def lay.el(+bk: Bk, +A: H.H, st: St) -> Maybe<&2, Lay> & St:
  lay.el.at(bk, ty.wnf(bk.w(bk), A), A, st)

def adt.xs(t: H.H) -> List<&2, H.H>:
  match t:
    case H.HAdt{k, x, r, s}:
      x
    case _:
      Nil{}

type LhJ is Data:
  LhOne{A: H.H, l: Lay}
  LhAm{am: Bool, A: H.H, l: Lay}
  LhMemo{key: String, A: H.H, l: Lay}
  LhHit{m: Maybe<&2, Lay>, key: String, A: H.H, l: Lay}
  LhZip{Fs: List<&2, H.H>, ls: List<&2, Lay>}
  LhArms{ar: List<&2, Arm>, xs: List<&2, H.H>}

type LhR is Data:
  LhR{l: Lay, ls: List<&2, Lay>, ar: List<&2, Arm>, hm: Map<&2, Lay>}

def lhr.l(+r: LhR) -> Lay:
  match r:
    case LhR{l, ls, ar, hm}:
      l

def lhr.ls(+r: LhR) -> List<&2, Lay>:
  match r:
    case LhR{l, ls, ar, hm}:
      ls

def lhr.ar(+r: LhR) -> List<&2, Arm>:
  match r:
    case LhR{l, ls, ar, hm}:
      ar

def lhr.hm(+r: LhR) -> Map<&2, Lay>:
  match r:
    case LhR{l, ls, ar, hm}:
      hm

def lh.leaf(+bk: Bk, A: H.H, +l: Lay, +fam: String, hm: Map<&2, Lay>) -> LhR:
  +w = Bool.and(lay.is_box(l), Bool.not(ty.holds(bk, A, HpFam{fam})))
  LhR{Bool.pick(Lay, w, W32(), l), Nil{}, Nil{}, hm}

def lh.cr.doms(+bk: Bk, m: Maybe<&2, W.Cr>, xs: List<&2, H.H>) -> List<&2, H.H>:
  match m:
    case Some{c}:
      ctr.doms(bk, c, Some{xs})
    case None{}:
      Nil{}

def lh.go(+fuel: Nat, +bk: Bk, j: LhJ, +fam: String, +hm: Map<&2, Lay>) -> LhR:
  match fuel j:
    case 0n _:
      LhR{BOX(), Nil{}, Nil{}, hm}
    case 1n+f LhOne{A, +l}:
      lh.go(f, bk, LhAm{lay.am(l), A, l}, fam, hm)
    case 1n+f LhAm{False{}, A, l}:
      lh.leaf(bk, A, l, fam, hm)
    case 1n+f LhAm{True{}, A, l}:
      +r = lh.go(f, bk, LhArms{lay.ar(l), adt.xs(ty.wnf(bk.w(bk), A))}, fam, hm)
      LhR{lay.pack(lhr.ar(r)), Nil{}, Nil{}, lhr.hm(r)}
    case 1n+f LhMemo{+key, A, l}:
      lh.go(f, bk, LhHit{C.mp.find(Lay, hm, key), key, A, l}, fam, hm)
    case 1n+f LhHit{Some{x}, key, A, l}:
      LhR{x, Nil{}, Nil{}, hm}
    case 1n+f LhHit{None{}, +key, A, l}:
      +r = lh.go(f, bk, LhOne{A, l}, fam, hm)
      +x = lhr.l(r)
      LhR{x, Nil{}, Nil{}, Map.set(&2, Lay, lhr.hm(r), key, x)}
    case 1n+f LhZip{Nil{}, _}:
      LhR{BOX(), Nil{}, Nil{}, hm}
    case 1n+f LhZip{_, Nil{}}:
      LhR{BOX(), Nil{}, Nil{}, hm}
    case 1n+f LhZip{Con{+F, Fr}, Con{l, lr}}:
      +a = lh.go(f, bk, LhMemo{fam ++ " " ++ K.tkey([F]), F, l}, fam, hm)
      +b = lh.go(f, bk, LhZip{Fr, lr}, fam, lhr.hm(a))
      LhR{BOX(), lhr.l(a) <> lhr.ls(b), Nil{}, lhr.hm(b)}
    case 1n+f LhArms{Nil{}, xs}:
      LhR{BOX(), Nil{}, Nil{}, hm}
    case 1n+f LhArms{Con{Arm{+k, ls}, r}, +xs}:
      +Fs = lh.cr.doms(bk, bk.cr(bk, k), xs)
      +a = lh.go(f, bk, LhZip{Fs, ls}, fam, hm)
      +b = lh.go(f, bk, LhArms{r, xs}, fam, lhr.hm(a))
      LhR{BOX(), Nil{}, Arm{k, lhr.ls(a)} <> lhr.ar(b), lhr.hm(b)}

def lay.holds(+bk: Bk, A: H.H, l: Lay, +fam: String, hm: Map<&2, Lay>) -> Lay & Map<&2, Lay>:
  +r = lh.go(4294967295n, bk, LhOne{A, l}, fam, hm)
  (lhr.l(r), lhr.hm(r))

def fn.n(+f: Fn) -> U32:
  match f:
    case Fn{n, h, live, nl, lays, ret}:
      n

def fn.ho(+f: Fn) -> Maybe<&2, H.H>:
  match f:
    case Fn{n, h, live, nl, lays, ret}:
      h

def fn.live(+f: Fn) -> List<&2, Dom>:
  match f:
    case Fn{n, h, live, nl, lays, ret}:
      live

def fn.lays.of(+f: Fn) -> List<&2, Lay>:
  match f:
    case Fn{n, h, live, nl, lays, ret}:
      lays

def fn.ret(+f: Fn) -> Lay:
  match f:
    case Fn{n, h, live, nl, lays, ret}:
      ret

def sp.t(+s: Sp) -> H.H:
  match s:
    case Sp{h, t, all, args, live, k, b, xs}:
      t

def sp.all(+s: Sp) -> List<&2, H.H>:
  match s:
    case Sp{h, t, all, args, live, k, b, xs}:
      all

def sp.live(+s: Sp) -> List<&2, Bool>:
  match s:
    case Sp{h, t, all, args, live, k, b, xs}:
      live

def sp.xs(+s: Sp) -> List<&2, H.H>:
  match s:
    case Sp{h, t, all, args, live, k, b, xs}:
      xs

def dom.q(d: Dom) -> C.Q:
  match d:
    case Dom{q, k, A}:
      q

def dom.k(d: Dom) -> String:
  match d:
    case Dom{q, k, A}:
      k

def fl.fb(+r: Fl) -> Fb:
  match r:
    case Fl{fb, st}:
      fb

def fl.st(+r: Fl) -> St:
  match r:
    case Fl{fb, st}:
      st

def fb.srcs.of(+fb: Fb) -> List<&2, String>:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, fx}:
      os.list(srcs)

def fb.srcs.os(+fb: Fb) -> Os:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, fx}:
      srcs

def fb.deps.of(+fb: Fb) -> Map<&2, List<&2, String>>:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, fx}:
      deps

def fb.bangs.os(+fb: Fb) -> Os:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, fx}:
      bangs

def fb.sites.of(+fb: Fb) -> Map<&2, U32>:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, Oc{ks, m}, fx}:
      m

def fb.effs.of(+fb: Fb) -> List<&2, Ex>:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, Fx{effs, em, fids, e}}:
      List.reverse(&2, Ex, effs)

def fb.fids.of(+fb: Fb) -> List<&2, String>:
  match fb:
    case Fb{srcs, deps, fr, bq, bangs, sites, Fx{effs, em, fids, e}}:
      os.list(fids)

def ex.m(+e: Ex) -> String:
  match e:
    case Ex{p, m, s}:
      m

def ex.src(+e: Ex) -> List<&2, U32>:
  match e:
    case Ex{p, m, s}:
      s

def var.k(t: H.H) -> String:
  match t:
    case H.HVar{k, i, s}:
      k
    case _:
      ""

def st.probe(k: String, st: St) -> H.H & St:
  match st:
    case St{+pn, tg, lid, os, fs, ls, nd, um}:
      (probe.of(k, pn), St{(pn + 1 : U32), tg, lid, os, fs, ls, nd, um})

def ps.ids(ps: List<&2, H.H>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, r}:
      var.i(p) <> ps.ids(r)

def hb.open.go(+fuel: Nat, ps: List<&2, H.H>, vs: List<&2, H.H>, qs: List<&2, C.Q>, +tg: U32, +first: Bool) -> List<&2, H.HB>:
  match fuel ps vs:
    case 0n _ _:
      Nil{}
    case 1n+f Con{p, pr} Con{v, vr}:
      match qs:
        case Con{q, qr}:
          H.HB{var.k(p), Bool.pick(U32, first, tg, 0), q, v} <> hb.open.go(f, pr, vr, qr, tg, False{})
        case Nil{}:
          H.HB{var.k(p), Bool.pick(U32, first, tg, 0), C.QL{}, v} <> hb.open.go(f, pr, vr, Nil{}, tg, False{})
    case _ _ _:
      Nil{}

def hb.open(ps: List<&2, H.H>, vs: List<&2, H.H>, qs: List<&2, C.Q>, +tg: U32, +first: Bool) -> List<&2, H.HB>:
  hb.open.go(4294967295n, ps, vs, qs, tg, first)

def let.open(+ps: List<&2, H.H>, vs: List<&2, H.H>, +b: H.H, qs: List<&2, C.Q>, st: St) -> H.H & St:
  match st:
    case St{pn, +tg, lid, os, fs, ls, nd, um}:
      +l : H.H = H.HLet{hb.open(ps, vs, qs, tg, True{}), H.ClO{ps.ids(ps), H.h.keep(b)}, C.NoSp{}}
      (l, St{pn, (tg + TAGW() : U32), lid, Map.set(&2, Op, os, U32.show(tg), Op{ps, b}), fs, ls, nd, um})

def rebind.lam(k: String, +i: U32, s: C.Sp, q: C.Q, +ps: List<&2, H.H>, +b: H.H, st: St) -> H.H & St:
  match st:
    case St{pn, +tg, lid, os, fs, ls, nd, um}:
      +ti = tag.lam(tg, lam.i0(i))
      +l : H.H = H.HLam{k, ti, H.ClO{ps.ids(ps), H.h.keep(b)}, s, q}
      (l, St{pn, (tg + TAGW() : U32), lid, Map.set(&2, Op, os, U32.show(ti), Op{ps, b}), fs, ls, nd, um})

def rebind.let(bs: List<&2, H.HB>, vs: List<&2, H.H>, s: C.Sp, +ps: List<&2, H.H>, +b: H.H, st: St) -> H.H & St:
  match st:
    case St{pn, +tg, lid, os, fs, ls, nd, um}:
      +l : H.H = H.HLet{hb.put(bs, tg, vs, True{}), H.ClO{ps.ids(ps), H.h.keep(b)}, s}
      (l, St{pn, (tg + TAGW() : U32), lid, Map.set(&2, Op, os, U32.show(tg), Op{ps, b}), fs, ls, nd, um})

def term.eta.at(z: Bool, +bk: Bk, t: H.H, +T: H.H, +n: U32, st: St) -> H.H & St:
  match z st:
    case True{} st:
      (t, st)
    case False{} St{pn, tg, lid, os, fs, ls, nd, um}:
      +r = rt.one(W.eta.lam(ty.wnf(bk.w(bk), T), T, t, n), tg)
      (hs.head(hs.hs(r)), St{pn, hs.n(r), lid, os, fs, ls, nd, um})

def term.eta(+bk: Bk, t: H.H, T: H.H, +n: U32, st: St) -> H.H & St:
  term.eta.at(U32.is_eq(n, 0), bk, t, T, n, st)

def td.def_T(t: W.Td) -> H.H:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      T
    case _:
      H.HTyp{H.HQua{C.QL{}, C.NoSp{}}, C.NoSp{}}

def call.eta.fin(r: H.H & St) -> Maybe<&2, H.H> & St:
  match r:
    case (e, st):
      (Some{e}, st)

def call.eta.if(z: Bool, +bk: Bk, +k: String, +t: H.H, +all: List<&2, H.H>, +fn_n: U32, st: St) -> Maybe<&2, H.H> & St:
  match z:
    case True{}:
      (None{}, st)
    case False{}:
      +nall = U32.from_nat(List.length(&2, H.H, all))
      call.eta.fin(term.eta(bk, t, tele.fill(bk.w(bk), td.def_T(bk.td(bk, k)), all), (fn_n - nall : U32), st))

def call.eta.ref(+bk: Bk, +k: String, +t: H.H, +all: List<&2, H.H>, +nargs: Nat, st: St) -> Maybe<&2, H.H> & St:
  +fs = fun.of(bk, k, st)
  +f = fns.f(fs)
  call.eta.if(Nat.is_ge(nargs, List.length(&2, Dom, fn.live(f))), bk, k, t, all, fn.n(f), fns.st(fs))

def call.eta.hd(hd: H.H, +bk: Bk, +t: H.H, +all: List<&2, H.H>, +nargs: Nat, st: St) -> Maybe<&2, H.H> & St:
  match hd:
    case H.HRef{k, s, b}:
      call.eta.ref(bk, k, t, all, nargs, st)
    case _:
      (None{}, st)

def call.eta(+bk: Bk, +t: H.H, st: St) -> Maybe<&2, H.H> & St:
  +ps = term.spine(bk, t, st)
  +m = sps.sp(ps)
  call.eta.hd(sp.t(m), bk, t, sp.all(m), List.length(&2, H.H, sp.args(m)), sps.st(ps))

def ty.peel.go(fuel: Nat, x: H.H, ty: Maybe<&2, H.H>) -> H.H & Maybe<&2, H.H>:
  match fuel x:
    case 1n+f H.HAnn{a, T, s}:
      ty.peel.go(f, cf.force(a), Some{T})
    case 1n+f H.HRwt{e, p, a, s}:
      ty.peel.go(f, cf.force(a), ty)
    case _ x:
      (x, ty)

def ty.peel(tm: H.H, ty: Maybe<&2, H.H>) -> H.H & Maybe<&2, H.H>:
  ty.peel.go(4294967295n, cf.force(tm), ty)

def ty.or(m: Maybe<&2, H.H>) -> H.H:
  Maybe.default(&2, H.H, m, H.HTyp{H.HQua{C.QL{}, C.NoSp{}}, C.NoSp{}})

def ty.adt.at(w: H.H) -> Maybe<&2, H.H>:
  match w:
    case H.HAdt{k, x, r, s}:
      Some{H.HAdt{k, x, r, s}}
    case _:
      None{}

def ty.adt(+bk: Bk, m: Maybe<&2, H.H>) -> Maybe<&2, H.H>:
  match m:
    case None{}:
      None{}
    case Some{A}:
      ty.adt.at(ty.wnf(bk.w(bk), A))

type WbJ is Data:
  WbW{w: H.H}
  WbB{b: H.H, r: H.H}

def word.bits.go(+fuel: Nat, j: WbJ, +i: U32, +acc: U32) -> Maybe<&2, U32>:
  match fuel j:
    case 0n _:
      None{}
    case 1n+f WbW{H.HCtr{"WNil", Nil{}, s}}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(i, 32), Some{acc}, None{})
    case 1n+f WbW{H.HCtr{"WCon", Con{b, Con{r, Nil{}}}, s}}:
      word.bits.go(f, WbB{H.h.strip(b), r}, i, acc)
    case 1n+f WbB{H.HCtr{"True", Nil{}, sb}, r}:
      word.bits.go(f, WbW{H.h.strip(r)}, (i + 1 : U32), (acc + U32.shln(1, U32.to_nat(i)) : U32))
    case 1n+f WbB{H.HCtr{"False", Nil{}, sb}, r}:
      word.bits.go(f, WbW{H.h.strip(r)}, (i + 1 : U32), acc)
    case _ _:
      None{}

def u32.of.go(w: H.H, +want_f32: Bool) -> Maybe<&2, U32>:
  match w want_f32:
    case H.HU32{v, s} False{}:
      Some{v}
    case H.HF32{v, s} True{}:
      Some{v}
    case H.HCtr{"U32", Con{x, Nil{}}, s} False{}:
      word.bits.go(80n, WbW{H.h.strip(x)}, 0, 0)
    case H.HCtr{"F32", Con{x, Nil{}}, s} True{}:
      word.bits.go(80n, WbW{H.h.strip(x)}, 0, 0)
    case _ _:
      None{}

def u32.of.term(tm: H.H, +want_f32: Bool) -> Maybe<&2, U32>:
  u32.of.go(H.h.strip(tm), want_f32)

def op.bare.at(s: H.H) -> Bool:
  match s:
    case H.HVar{k, i, sp}:
      True{}
    case s:
      cf.const(s)

def op.bare(t: H.H) -> Bool:
  op.bare.at(cf.strip(t))

def rest.use.go(+bk: Bk, rs: List<&2, H.H>, +pi: String, +acc: U32, st: St) -> U32 & St:
  match rs:
    case Nil{}:
      (acc, st)
    case Con{r, t}:
      +u = term.uses(bk, r, st)
      rest.use.go(bk, t, pi, (acc + C.mp.get(U32, 0, us.m(u), pi) : U32), us.st(u))

def rest.use(+bk: Bk, rs: List<&2, H.H>, +pid: U32, st: St) -> U32 & St:
  rest.use.go(bk, rs, U32.show(pid), 0, st)

def let.live(+bk: Bk, +t: H.H, st: St) -> List<&2, Bool> & Op & St:
  +o = term.open(bk, t, st)
  +op = ops.o(o)
  +u = term.uses(bk, op.b(op), ops.st(o))
  (live.flags(op.ps(op), us.m(u)), op, us.st(u))

type Ua is Data:
  UaT{t: C.Tm}
  UaL{xs: List<&2, C.Tm>}
  UaB{bs: List<&2, C.Bnd>}

def ua.t(x: Ua) -> C.Tm:
  match x:
    case UaT{t}:
      t
    case _:
      C.TQnt{C.NoSp{}}

def ua.l(x: Ua) -> List<&2, C.Tm>:
  match x:
    case UaL{xs}:
      xs
    case _:
      Nil{}

def ua.b(x: Ua) -> List<&2, C.Bnd>:
  match x:
    case UaB{bs}:
      bs
    case _:
      Nil{}

def unann.go(+fuel: Nat, u: Ua) -> Ua:
  match fuel u:
    case 0n u:
      u
    case 1n+f UaT{C.TAnn{x, A, s}}:
      unann.go(f, UaT{x})
    case 1n+f UaT{C.TSub{i, v, b, s}}:
      unann.go(f, UaT{b})
    case 1n+f UaT{C.TLet{bs, b, s}}:
      UaT{C.TLet{ua.b(unann.go(f, UaB{bs})), ua.t(unann.go(f, UaT{b})), s}}
    case 1n+f UaT{C.TTyp{g, s}}:
      UaT{C.TTyp{ua.t(unann.go(f, UaT{g})), s}}
    case 1n+f UaT{C.TMin{a, b, s}}:
      UaT{C.TMin{ua.t(unann.go(f, UaT{a})), ua.t(unann.go(f, UaT{b})), s}}
    case 1n+f UaT{C.TAll{q, k, i, A, B, s}}:
      UaT{C.TAll{q, k, i, ua.t(unann.go(f, UaT{A})), ua.t(unann.go(f, UaT{B})), s}}
    case 1n+f UaT{C.TLam{k, i, b, s, q}}:
      UaT{C.TLam{k, i, ua.t(unann.go(f, UaT{b})), s, q}}
    case 1n+f UaT{C.TApp{a, x, s}}:
      UaT{C.TApp{ua.t(unann.go(f, UaT{a})), ua.t(unann.go(f, UaT{x})), s}}
    case 1n+f UaT{C.TAdt{k, xs, r, s}}:
      UaT{C.TAdt{k, ua.l(unann.go(f, UaL{xs})), r, s}}
    case 1n+f UaT{C.TCtr{k, xs, s}}:
      UaT{C.TCtr{k, ua.l(unann.go(f, UaL{xs})), s}}
    case 1n+f UaT{C.TMat{k, h, m, s}}:
      UaT{C.TMat{k, ua.t(unann.go(f, UaT{h})), ua.t(unann.go(f, UaT{m})), s}}
    case 1n+f UaT{C.TEql{a, b, A, s}}:
      UaT{C.TEql{ua.t(unann.go(f, UaT{a})), ua.t(unann.go(f, UaT{b})), ua.t(unann.go(f, UaT{A})), s}}
    case 1n+f UaT{C.TRwt{e, a, b, s}}:
      UaT{C.TRwt{ua.t(unann.go(f, UaT{e})), ua.t(unann.go(f, UaT{a})), ua.t(unann.go(f, UaT{b})), s}}
    case 1n+f UaT{t}:
      UaT{t}
    case 1n+f UaL{Nil{}}:
      UaL{Nil{}}
    case 1n+f UaL{Con{x, r}}:
      UaL{ua.t(unann.go(f, UaT{x})) <> ua.l(unann.go(f, UaL{r}))}
    case 1n+f UaB{Nil{}}:
      UaB{Nil{}}
    case 1n+f UaB{Con{C.Bnd{k, i, q, v}, r}}:
      UaB{C.Bnd{k, i, q, ua.t(unann.go(f, UaT{v}))} <> ua.b(unann.go(f, UaB{r}))}

def same.key(t: H.H, +d: U32) -> String:
  K.js.go(4294967295n, K.TjT{ua.t(unann.go(4294967295n, UaT{K.low(t, d)}))})

# the key every term K.low cannot lower gets: it names no one term, so it
# is no memo key and no proof two terms are the same (comp.ts keys its
# memos by the term object, and its term_lower does not fail)
def same.key.bad(+k: String) -> Bool:
  String.eq(k, K.js.go(4294967295n, K.TjT{C.THol{"bendbis: term_lower failed", C.NoSp{}}}))

def same.leaf(+kx: String, ky: String) -> Bool:
  Bool.and(String.eq(kx, ky), Bool.not(same.key.bad(kx)))

type SmJ is Data:
  SmOne{a: H.H, b: H.H, d: U32}
  SmTag{ok: Bool, x: H.H, y: H.H, d: U32}
  SmOk{ok: Bool, next: List<&2, SmJ>}
  SmZip{as: List<&2, H.H>, bs: List<&2, H.H>, d: U32}

def q.tag(q: C.Q) -> U32:
  match q:
    case C.QN{}:
      0
    case C.QL{}:
      1
    case C.QM{}:
      2

def same.go(+fuel: Nat, +bk: Bk, js: List<&2, SmJ>) -> Bool:
  match fuel js:
    case 0n _:
      False{}
    case _ Nil{}:
      True{}
    case 1n+f Con{SmOne{a, b, d}, r}:
      +x = H.h.strip(a)
      +y = H.h.strip(b)
      same.go(f, bk, SmTag{String.eq(h.tag(x), h.tag(y)), x, y, d} <> r)
    case 1n+f Con{SmTag{False{}, x, y, d}, r}:
      False{}
    case 1n+f Con{SmTag{True{}, x, y, +d}, r}:
      match x y:
        case H.HLam{+xk, xi, xcl, xs, xq} H.HLam{yk, yi, ycl, ys, yq}:
          +v : H.H = H.HVar{xk, d, C.NoSp{}}
          same.go(f, bk, SmOk{Bool.and(String.eq(xk, yk), U32.is_eq(q.tag(xq), q.tag(yq))), [SmOne{W.apc(bk.real(bk), xcl, v), W.apc(bk.real(bk), ycl, v), (d + 1 : U32)}]} <> r)
        case H.HApp{xf, xx, xs} H.HApp{yf, yx, ys}:
          same.go(f, bk, SmOne{xf, yf, d} <> SmOne{xx, yx, d} <> r)
        case H.HCtr{xk, +xxs, xs} H.HCtr{yk, +yxs, ys}:
          same.go(f, bk, SmOk{Bool.and(String.eq(xk, yk), Nat.is_eq(List.length(&2, H.H, xxs), List.length(&2, H.H, yxs))), [SmZip{xxs, yxs, d}]} <> r)
        case H.HMat{xk, xh, xm, xs} H.HMat{yk, yh, ym, ys}:
          same.go(f, bk, SmOk{String.eq(xk, yk), [SmOne{xh, yh, d}, SmOne{xm, ym, d}]} <> r)
        case x y:
          same.go(f, bk, SmOk{same.leaf(same.key(x, d), same.key(y, d)), Nil{}} <> r)
    case 1n+f Con{SmOk{False{}, next}, r}:
      False{}
    case 1n+f Con{SmOk{True{}, next}, r}:
      same.go(f, bk, List.append(&2, SmJ, next, r))
    case 1n+f Con{SmZip{Nil{}, Nil{}, d}, r}:
      same.go(f, bk, r)
    case 1n+f Con{SmZip{Con{a, as}, Con{b, bs}, +d}, r}:
      same.go(f, bk, SmOne{a, b, d} <> SmZip{as, bs, d} <> r)
    case 1n+f Con{SmZip{as, bs, d}, r}:
      False{}

def term.same(+bk: Bk, a: H.H, b: H.H) -> Bool:
  same.go(4294967295n, bk, [SmOne{a, b, 536870912}])

# c_ids tokenizer (linear over raw bytes, preserving comments/strings/NULs)
type Ct is Data:
  CtRaw{bs: List<&2, U32>}
  CtId{cid: Bool, k: String}

type Cs is Data:
  Cs{rest: List<&2, U32>, prev: U32, raw: List<&2, U32>, id: Maybe<&2, Id>}

def ct.line(xs: List<&2, U32>, +last: U32, raw: List<&2, U32>) -> Cs:
  match xs:
    case Con{10, t}:
      Cs{Con{10, t}, last, raw, None{}}
    case Con{13, t}:
      Cs{Con{13, t}, last, raw, None{}}
    case Con{+c, t}:
      ct.line(t, c, c <> raw)
    case Nil{}:
      Cs{Nil{}, last, raw, None{}}

type Cp is Data:
  CpOk{rest: List<&2, U32>, raw: List<&2, U32>}
  CpNo{}

def ct.block(xs: List<&2, U32>, raw: List<&2, U32>) -> Cp:
  match xs:
    case Con{42, Con{47, t}}:
      CpOk{t, 47 <> 42 <> raw}
    case Con{c, t}:
      ct.block(t, c <> raw)
    case Nil{}:
      CpNo{}

def ct.str.go(fuel: Nat, k: U32, xs: List<&2, U32>, +q: U32, +nl: Bool, raw: List<&2, U32>) -> Cp:
  match fuel k xs:
    case 0n _ _:
      CpNo{}
    case 1n+f 1 Con{c, t}:
      CpOk{t, c <> raw}
    case 1n+f 0 Con{c, +t}:
      ct.str.go(f, str.cls(t, q, nl), t, q, nl, c <> raw)
    case 1n+f 3 Con{c, Con{d, +t}}:
      ct.str.go(f, str.cls(t, q, nl), t, q, nl, d <> c <> raw)
    case _ _ _:
      CpNo{}

def ct.str(+xs: List<&2, U32>, +q: U32, +nl: Bool, raw: List<&2, U32>) -> Cp:
  ct.str.go(4294967295n, str.cls(xs, q, nl), xs, q, nl, raw)

def ct.or(m: Cp, +last: U32, +c: U32, r: List<&2, U32>, raw: List<&2, U32>) -> Cs:
  match m:
    case CpOk{t, rw}:
      Cs{t, last, rw, None{}}
    case CpNo{}:
      Cs{r, c, c <> raw, None{}}

def ct.slash(+c: U32, +r: List<&2, U32>, +raw: List<&2, U32>) -> Cs:
  match r:
    case Con{47, t}:
      ct.line(t, 47, 47 <> c <> raw)
    case Con{42, t}:
      ct.or(ct.block(t, 42 <> c <> raw), 47, c, r, raw)
    case _:
      Cs{r, c, c <> raw, None{}}

def ct.id.at(s: Sx, +c: U32, r: List<&2, U32>, raw: List<&2, U32>) -> Cs:
  match s:
    case Sx{rest, p, Some{i}}:
      Cs{rest, p, raw, Some{i}}
    case Sx{rest, p, None{}}:
      Cs{r, c, c <> raw, None{}}

def ct.id(+cid: Bool, +c: U32, +r: List<&2, U32>, raw: List<&2, U32>) -> Cs:
  ct.id.at(id.try(cid, c, r), c, r, raw)

def ct.step(+c: U32, +r: List<&2, U32>, +prev: U32, +raw: List<&2, U32>) -> Cs:
  match c:
    case 47:
      ct.slash(c, r, raw)
    case 34:
      ct.or(ct.str(r, 34, False{}, c <> raw), 34, c, r, raw)
    case 39:
      ct.or(ct.str(r, 39, False{}, c <> raw), 39, c, r, raw)
    case 96:
      ct.or(ct.str(r, 96, True{}, c <> raw), 96, c, r, raw)
    case 67:
      Bool.pick(Cs, is.idc(prev), Cs{r, c, c <> raw, None{}}, ct.id(True{}, c, r, raw))
    case 70:
      Bool.pick(Cs, is.idc(prev), Cs{r, c, c <> raw, None{}}, ct.id(False{}, c, r, raw))
    case _:
      Cs{r, c, c <> raw, None{}}

def ct.push.raw(raw: List<&2, U32>, acc: List<&2, Ct>) -> List<&2, Ct>:
  match raw:
    case Nil{}:
      acc
    case raw:
      CtRaw{List.reverse(&2, U32, raw)} <> acc

def cs.rest(+s: Cs) -> List<&2, U32>:
  match s:
    case Cs{rest, p, rw, i}:
      rest

def cs.prev(+s: Cs) -> U32:
  match s:
    case Cs{rest, p, rw, i}:
      p

def cs.raw(+s: Cs) -> List<&2, U32>:
  match s:
    case Cs{rest, p, rw, None{}}:
      rw
    case Cs{rest, p, rw, Some{i}}:
      Nil{}

def cs.acc(+s: Cs, acc: List<&2, Ct>) -> List<&2, Ct>:
  match s:
    case Cs{rest, p, rw, None{}}:
      acc
    case Cs{rest, p, rw, Some{Id{cid, k}}}:
      CtId{cid, k} <> ct.push.raw(rw, acc)

def ct.go(+fuel: Nat, xs: List<&2, U32>, +prev: U32, raw: List<&2, U32>, acc: List<&2, Ct>) -> List<&2, Ct>:
  match fuel xs:
    case 0n _:
      List.reverse(&2, Ct, ct.push.raw(raw, acc))
    case _ Nil{}:
      List.reverse(&2, Ct, ct.push.raw(raw, acc))
    case 1n+f Con{+c, +r}:
      +s = ct.step(c, r, prev, raw)
      ct.go(f, cs.rest(s), cs.prev(s), cs.raw(s), cs.acc(s, acc))

def c.toks(xs: List<&2, U32>) -> List<&2, Ct>:
  ct.go(4294967295n, xs, 10, Nil{}, Nil{})

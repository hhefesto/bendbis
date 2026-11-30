import Base
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Check.bend as K
import ./Valid.bend as V
import ./Show.bend as S
import ./Load.bend as Ld

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Comp: `bendbis FILE -o X.c`, comp.ts's compile_book (milestone 5). The
# file is read and checked as book_read does (Valid), then main_pure gives
# the book a main that prints, or refuses main's type, and the C emitter
# writes the program. DESIGN.md, "Milestone 5", has the port's design.

# The answer
# ----------

# compile_book's: the C text, or the message comp.ts's die threw
type Co is Data:
  CoOk{c: String}
  CoErr{m: String}

def co.rn(r: Co, +out: String) -> V.Rn:
  match r:
    case CoOk{c}:
      V.RnFile{out, c}
    case CoErr{m}:
      V.RnOut{V.Out{"Error: " ++ m ++ "\n", True{}, 1}}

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

# Show
# ----

# main_pure's refusal
def refuse.msg(T: H.H) -> String:
  "main's type " ++ S.term.show(S.NoFl{}, K.low(T, 0), 0, Nil{}) ++ " cannot be printed (a function, a Type, an erased or dependent field)"

def MARK() -> U32:
  1073741824

# a constructor's binders once its datatype's arguments fill it: the
# fields, each a variable MARK + n (main_pure's fields)
def ctr.doms.go(fuel: Nat, +w: W.W, o: To, +n: U32, acc: List<&2, Dom>) -> List<&2, Dom>:
  match fuel o:
    case 0n _:
      List.reverse(&2, Dom, acc)
    case 1n+f ToAll{q, +k, A, cl}:
      ctr.doms.go(f, w, tele.open(w, W.apc(W.w.real(w), cl, H.HVar{k, (MARK() + n : U32), C.NoSp{}})), (n + 1 : U32), Dom{q, k, A} <> acc)
    case 1n+f ToEnd{r}:
      List.reverse(&2, Dom, acc)

# the last n of xs
def last.n(-A: Data, +xs: List<&2, A>, +n: U32) -> List<&2, A>:
  List.drop(&2, A, xs, (List.length(&2, A, xs) - U32.to_nat(n) : Nat))

# a field list's types, or None if one is erased (main_pure refuses it)
def flds.tys(ds: List<&2, Dom>, acc: List<&2, H.H>) -> Maybe<&2, List<&2, H.H>>:
  match ds:
    case Nil{}:
      Some{acc}
    case Con{Dom{C.QN{}, k, A}, r}:
      None{}
    case Con{Dom{q, k, A}, r}:
      flds.tys(r, A <> acc)

# the field types of each constructor of a datatype (its arguments xs), or
# None if one is erased; cur, the last constructor's
def ctrs.tys(+w: W.W, cs: List<&2, W.Cr>, cur: Maybe<&2, List<&2, H.H>>, +xs: List<&2, H.H>, acc: List<&2, H.H>) -> Maybe<&2, List<&2, H.H>>:
  match cs cur:
    case _ None{}:
      None{}
    case Nil{} Some{ts}:
      Some{List.append(&2, H.H, ts, acc)}
    case Con{W.Cr{k, n, T, f}, r} Some{ts}:
      ctrs.tys(w, r, flds.tys(last.n(Dom, ctr.doms.go(4294967295n, w, tele.open(w, tele.fill(w, T, xs)), 0, Nil{}), n), Nil{}), xs, List.append(&2, H.H, ts, acc))

def is.word(+k: String) -> Bool:
  Bool.or(Bool.or(String.eq(k, "U32"), String.eq(k, "F32")), Bool.or(Bool.or(String.eq(k, "Nat"), String.eq(k, "Char")), String.eq(k, "String")))

# printable's work: a type, its whnf, a datatype's name and whether it is a
# word or walked, then what it is, then its fields
type Pi is Data:
  PiT{t: H.H}
  PiU{u: H.H}
  PiK{k: String, x: List<&2, H.H>, word: Bool, seen: Bool, key: String}
  PiD{x: List<&2, H.H>, arr: Bool, op: Bool, t: W.Td}
  PiF{fs: Maybe<&2, List<&2, H.H>>}

def pis.of(ts: List<&2, H.H>) -> List<&2, Pi>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, r}:
      PiT{t} <> pis.of(r)

# main_pure's walk of main's type: a word, an equality, a datatype whose
# every field is live and printable (each instance once), an Array of a
# printable element; anything else is refused (a function, a Type, an
# erased field, an IO.OP). seen holds the instances walked.
def printable.go(fuel: Nat, +w: W.W, js: List<&2, Pi>, +seen: Map<&2, Bool>) -> Bool:
  match fuel js:
    case 0n _:
      False{}
    case _ Nil{}:
      True{}
    case 1n+f Con{PiT{t}, r}:
      printable.go(f, w, PiU{ty.wnf(w, t)} <> r, seen)
    case 1n+f Con{PiU{u}, r}:
      match u:
        case H.HEql{a, b, A, s}:
          printable.go(f, w, r, seen)
        case H.HAdt{+k, +x, +rr, +s}:
          +key = K.tkey([H.HAdt{k, x, rr, s}])
          printable.go(f, w, PiK{k, x, is.word(k), C.mp.has(Bool, seen, key), key} <> r, seen)
        case _:
          False{}
    case 1n+f Con{PiK{k, x, True{}, sn, key}, r}:
      printable.go(f, w, r, seen)
    case 1n+f Con{PiK{k, x, False{}, True{}, key}, r}:
      printable.go(f, w, r, seen)
    case 1n+f Con{PiK{+k, x, False{}, False{}, key}, r}:
      printable.go(f, w, PiD{x, String.eq(k, "Array"), String.eq(k, "IO.OP"), W.td.get(W.w.real(w), k)} <> r, Map.set(&2, Bool, seen, key, True{}))
    case 1n+f Con{PiD{x, True{}, op, t}, r}:
      printable.go(f, w, List.append(&2, Pi, pis.of(List.take(&2, H.H, x, 1n)), r), seen)
    case 1n+f Con{PiD{x, False{}, True{}, t}, r}:
      False{}
    case 1n+f Con{PiD{x, False{}, False{}, W.TdAdt{n, g, T, cs, b}}, r}:
      printable.go(f, w, PiF{ctrs.tys(w, cs, Some{Nil{}}, x, Nil{})} <> r, seen)
    case 1n+f Con{PiD{x, False{}, False{}, t}, r}:
      False{}
    case 1n+f Con{PiF{None{}}, r}:
      False{}
    case 1n+f Con{PiF{Some{fs}}, r}:
      printable.go(f, w, List.append(&2, Pi, pis.of(fs), r), seen)

def printable(+w: W.W, T: H.H) -> Bool:
  printable.go(4294967295n, w, [PiT{T}], Map.new(&2, Bool))

# Compile
# -------

def tld.runs(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, Some{v}, b, u, ffi, l, rs}:
      True{}
    case W.TdDef{n, x, T, None{}, b, u, ffi, l, rs}:
      ffi
    case _:
      False{}

def td.T(t: W.Td) -> H.H:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      T
    case W.TdAdt{n, g, T, c, b}:
      T
    case W.TdNo{}:
      H.HTyp{H.HQua{C.QL{}, C.NoSp{}}, C.NoSp{}}

# the names the compiler encodes itself: OWNED
def OWNED() -> List<&2, String>:
  ["IO", "Sigma", "String", "Word.Con", "IO.OP", "Result", "Poll", "Maybe", "Bool", "Unit", "Nat", "Bool", "U32", "F32", "Char", "Array", "String"]

def owned.is(+tl: Map<&2, W.Td>, +k: String) -> Bool:
  Bool.and(Bool.not(K.td.is_no(W.td.get(tl, k))), Bool.not(K.td.b(W.td.get(tl, k))))

def owned.pick(z: Bool, +k: String, r: Maybe<&2, String>) -> Maybe<&2, String>:
  match z:
    case True{}:
      Some{S.name.key(k) ++ " is a name the compiler encodes itself: name yours apart"}
    case False{}:
      r

def owned.find(+tl: Map<&2, W.Td>, ks: List<&2, String>) -> Maybe<&2, String>:
  match ks:
    case Nil{}:
      None{}
    case Con{+k, r}:
      owned.pick(owned.is(tl, k), k, owned.find(tl, r))

# file_owned: the first of OWNED the file declares itself
def owned.bad(+tl: Map<&2, W.Td>) -> Maybe<&2, String>:
  owned.find(tl, OWNED())

# main_pure's choice: an IO main as it is, or main's type printed (not yet
# ported: the C lane's programs with a printable main get CoErr for now)
def compile.io(io: Bool, pr: Bool, T: H.H) -> Co:
  match io pr:
    case False{} False{}:
      CoErr{refuse.msg(T)}
    case _ _:
      CoErr{"bendbis: the C emitter is not ported yet"}

def compile.runs(no_io: Bool, runs: Bool, +tl: Map<&2, W.Td>, +T: H.H) -> Co:
  match no_io runs:
    case True{} _:
      CoErr{"a build needs import Base"}
    case False{} False{}:
      CoErr{"no main to run"}
    case False{} True{}:
      compile.io(V.main.io(tl, T), printable(W.W{tl, tl, False{}}, T), T)

def compile.owned(m: Maybe<&2, String>, +tl: Map<&2, W.Td>) -> Co:
  match m:
    case Some{e}:
      CoErr{e}
    case None{}:
      compile.runs(K.td.is_no(W.td.get(tl, "IO")), tld.runs(W.td.get(tl, "main")), tl, td.T(W.td.get(tl, "main")))

# compile_book: main_pure (file_owned, IO, main), then the emitter
def compile.main(+tl: Map<&2, W.Td>) -> Co:
  compile.owned(owned.bad(tl), tl)

def emit.ok(z: Bool, +n: U32, +tl: Map<&2, W.Td>, +out: String) -> V.Rn:
  match z:
    case True{}:
      V.RnOut{V.out.fail(V.todo.msg(n))}
    case False{}:
      co.rn(compile.main(tl), out)

# book_read's answer on an entry the loader read, then compile_book
def emit.valid(r: K.KR<Unit>, +hols: U32, +fs: List<&2, K.Fi>, +out: String) -> V.Rn:
  match r:
    case K.KErr{e}:
      V.RnOut{V.out.fail(V.ek.show(fs, e))}
    case K.KOk{v, K.Ks{tl, ct, tp, rs, g, f2, +h, el}}:
      emit.ok(U32.is_gt((hols + h : U32), 0), (hols + h : U32), tl, out)

# `bend FILE -o out` (out a .c file) on an entry the loader read
def emit.ld(+ld: Ld.Ld, +base: String, +bc: V.Bc, +out: String) -> V.Rn:
  +frs = List.reverse(&2, Ld.Fr, Ld.ld.files(ld))
  +bb = V.bb.frs(frs, base, V.bb.over(V.frs.has.base(frs), bc))
  +evs = V.bb.evs(bb)
  emit.valid(V.book.valid(evs, V.bb.tl(bb), bc, V.ks.of(V.bb.th(bb), V.bb.ct(bb), V.bb.fs(bb))), V.ld.hols(ld), V.bb.fs(bb), out)

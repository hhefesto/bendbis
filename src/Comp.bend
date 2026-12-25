import Base
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Check.bend as K
import ./Valid.bend as V
import ./Show.bend as S
import ./Load.bend as Ld
import ./Cb.bend as Cb
import ./Path.bend as Pa
import ./Lex.bend as L
import ./Pure.bend as P
import ./Em5.bend as E5
import ./Native.bend as Nv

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

# Show
# ----

# main_pure's refusal
def refuse.msg(T: H.H) -> String:
  "main's type " ++ S.term.show(S.NoFl{}, K.low(T, 0), 0, Nil{}) ++ " cannot be printed (a function, a Type, an erased or dependent field)"

def MARK() -> U32:
  1073741824

# a constructor's binders once its datatype's arguments fill it: the
# fields, each a variable MARK + n (main_pure's fields)
def ctr.doms.go(fuel: Nat, +w: W.W, o: Cb.To, +n: U32, acc: List<&2, Cb.Dom>) -> List<&2, Cb.Dom>:
  match fuel o:
    case 0n _:
      List.reverse(&2, Cb.Dom, acc)
    case 1n+f Cb.ToAll{q, +k, A, cl}:
      ctr.doms.go(f, w, Cb.tele.open(w, W.apc(W.w.real(w), cl, H.HVar{k, (MARK() + n : U32), C.NoSp{}})), (n + 1 : U32), Cb.Dom{q, k, A} <> acc)
    case 1n+f Cb.ToEnd{r}:
      List.reverse(&2, Cb.Dom, acc)

# a field list's types, or None if one is erased (main_pure refuses it)
def flds.tys(ds: List<&2, Cb.Dom>, acc: List<&2, H.H>) -> Maybe<&2, List<&2, H.H>>:
  match ds:
    case Nil{}:
      Some{acc}
    case Con{Cb.Dom{C.QN{}, k, A}, r}:
      None{}
    case Con{Cb.Dom{q, k, A}, r}:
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
      ctrs.tys(w, r, flds.tys(Cb.last.n(Cb.Dom, ctr.doms.go(4294967295n, w, Cb.tele.open(w, Cb.tele.fill(w, T, xs)), 0, Nil{}), n), Nil{}), xs, List.append(&2, H.H, ts, acc))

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
      printable.go(f, w, PiU{Cb.ty.wnf(w, t)} <> r, seen)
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

# the C emitter on an IO main (being ported, layer by layer): for now, an
# OUT ending in .book gets file_book's tables (gate/m5book.sh), any other
# OUT the message that the emitter is not ported yet
def book.dump(lays: Bool, +bk: Cb.Bk, +r: Cb.Fl) -> String:
  match lays:
    case True{}:
      Cb.dump.lays(bk, r)
    case False{}:
      Cb.dump.fl(r)

def book.co(+r: Cb.Fl, e: Maybe<&2, String>, lays: Bool, +bk: Cb.Bk) -> Co:
  match e:
    case Some{m}:
      CoErr{m}
    case None{}:
      CoOk{book.dump(lays, bk, r)}

def c.co(o: E5.Out) -> Co:
  match o:
    case E5.OutOk{c}:
      CoOk{c}
    case E5.OutErr{m}:
      CoErr{m}

# the C text: file_book, then the emitter (src/Em1..Em5.bend)
def c.of(+r: Cb.Fl, e: Maybe<&2, String>, +bk: Cb.Bk) -> Co:
  match e:
    case Some{m}:
      CoErr{m}
    case None{}:
      c.co(E5.compile(bk, r))

def compile.book(z: Bool, lays: Bool, +tl: Map<&2, W.Td>, ct: Map<&2, W.Cr>, ef: Map<&2, Cb.Ef>) -> Co:
  match z:
    case True{}:
      +bk = Cb.bk.new(W.W{tl, tl, False{}}, ct, ef)
      +r = Cb.file.book(bk)
      book.co(r, Cb.fl.err(r), lays, bk)
    case False{}:
      +bk = Cb.bk.new(W.W{tl, tl, False{}}, ct, ef)
      +r = Cb.file.book(bk)
      c.of(r, Cb.fl.err(r), bk)

# what main_pure reads past the checked entries: the checker's state, the
# parser's tables and its next file id, and Base checked
type Pb is Data:
  Pb{ks: K.Ks, bk: L.Bk, fid: U32, bc: V.Bc, frs: List<&2, Ld.Fr>}

def pure.pb(+tl: Map<&2, W.Td>, +ct: Map<&2, W.Cr>, pb: Pb) -> P.Pr:
  match pb:
    case Pb{ks, bk, fid, bc, frs}:
      P.pure(tl, ct, ks, bk, fid, bc, frs)

# OUT ending in .book or .lays gets the layer gates' tables
def out.dev(+out: String) -> Bool:
  Bool.or(String.ends_with(out, ".book"), String.ends_with(out, ".lays"))

# OUT ending in .src gets main_pure's source (the src layer gate)
def pure.ok(z: Bool, +out: String, tl: Map<&2, W.Td>, ct: Map<&2, W.Cr>, src: String, ef: Map<&2, Cb.Ef>) -> Co:
  match z:
    case True{}:
      CoOk{src}
    case False{}:
      compile.book(out.dev(out), String.ends_with(out, ".lays"), tl, ct, ef)

def pure.co(r: P.Pr, +out: String, ef: Map<&2, Cb.Ef>) -> Co:
  match r:
    case P.PrOk{tl, ct, src}:
      pure.ok(String.ends_with(out, ".src"), out, tl, ct, src, ef)
    case P.PrErr{m}:
      CoErr{m}

# main_pure's choice: an IO main as it is, else main's type printed by the
# show defs (src/Pure.bend), or refused
def compile.io(io: Bool, pr: Bool, T: H.H, +tl: Map<&2, W.Td>, ct: Map<&2, W.Cr>, +out: String, ef: Map<&2, Cb.Ef>, pb: Pb) -> Co:
  match io pr:
    case False{} False{}:
      CoErr{refuse.msg(T)}
    case True{} _:
      compile.book(out.dev(out), String.ends_with(out, ".lays"), tl, ct, ef)
    case False{} True{}:
      pure.co(pure.pb(tl, ct, pb), out, ef)

def compile.runs(no_io: Bool, runs: Bool, +tl: Map<&2, W.Td>, ct: Map<&2, W.Cr>, +T: H.H, +out: String, ef: Map<&2, Cb.Ef>, pb: Pb) -> Co:
  match no_io runs:
    case True{} _:
      CoErr{"a build needs import Base"}
    case False{} False{}:
      CoErr{"no main to run"}
    case False{} True{}:
      compile.io(V.main.io(tl, T), printable(W.W{tl, tl, False{}}, T), T, tl, ct, out, ef, pb)

def compile.owned(m: Maybe<&2, String>, +tl: Map<&2, W.Td>, ct: Map<&2, W.Cr>, +out: String, ef: Map<&2, Cb.Ef>, pb: Pb) -> Co:
  match m:
    case Some{e}:
      CoErr{e}
    case None{}:
      compile.runs(K.td.is_no(W.td.get(tl, "IO")), tld.runs(W.td.get(tl, "main")), tl, ct, td.T(W.td.get(tl, "main")), out, ef, pb)

# compile_book: main_pure (file_owned, IO, main), then the emitter
def compile.main(+tl: Map<&2, W.Td>, ct: Map<&2, W.Cr>, +out: String, ef: Map<&2, Cb.Ef>, pb: Pb) -> Co:
  compile.owned(owned.bad(tl), tl, ct, out, ef, pb)

def emit.ok(z: Bool, +n: U32, +tl: Map<&2, W.Td>, ct: Map<&2, W.Cr>, +out: String, ef: Map<&2, Cb.Ef>, pb: Pb) -> V.Rn:
  match z:
    case True{}:
      V.RnOut{V.out.fail(V.todo.msg(n))}
    case False{}:
      co.rn(compile.main(tl, ct, out, ef, pb), out)

# book_read's answer on an entry the loader read, then compile_book (bk,
# fid: the loader's parser tables and next file id; bc: Base checked)
def emit.valid(r: K.KR<Unit>, +hols: U32, +fs: List<&2, K.Fi>, +out: String, ef: Map<&2, Cb.Ef>, bk: L.Bk, fid: U32, bc: V.Bc, frs: List<&2, Ld.Fr>) -> V.Rn:
  match r:
    case K.KErr{e}:
      V.RnOut{V.out.fail(V.ek.show(fs, e))}
    case K.KOk{v, +ks}:
      +h = P.ks.hols(ks)
      emit.ok(U32.is_gt((hols + h : U32), 0), (hols + h : U32), K.ks.tl(ks), P.ks.ct(ks), out, ef, Pb{ks, bk, fid, bc, frs})

# `bend FILE -o out` (out a .c file) on an entry the loader read
def emit.ld(+ld: Ld.Ld, +base: String, +bc: V.Bc, +out: String, ef: Map<&2, Cb.Ef>) -> V.Rn:
  +frs = List.reverse(&2, Ld.Fr, Ld.ld.files(ld))
  +bb = V.bb.frs(frs, base, V.bb.over(V.frs.has.base(frs), bc))
  +evs = V.bb.evs(bb)
  emit.valid(V.book.valid.seq(evs, V.bb.tl(bb), bc, V.ks.of(V.bb.th(bb), V.bb.ct(bb), V.bb.fs(bb), W.el.nil())), V.ld.hols(ld), V.bb.fs(bb), out, ef, Ld.ld.bk(ld), Ld.ld.fid(ld), bc, frs)

# Effect sources
# --------------
# effect_src reads a foreign def's C source (its first .c import, from the
# declaring file's directory) as file_book meets it; bendbis reads them all
# first (Base's from Base's frames, kept in V.Bc), then compiles purely

type Fe is Data:
  Fe{k: String, path: String, m: String}

def imp.cls(xs: List<&2, String>) -> Bool:
  match xs:
    case Con{x, r}:
      String.ends_with(x, ".c")
    case Nil{}:
      False{}

def imp.go(xs: List<&2, String>, z: Bool) -> Maybe<&2, String>:
  match xs z:
    case Con{x, r} True{}:
      Some{x}
    case Con{x, +r} False{}:
      imp.go(r, imp.cls(r))
    case Nil{} _:
      None{}

def imp.c(+xs: List<&2, String>) -> Maybe<&2, String>:
  imp.go(xs, imp.cls(xs))

def fe.of(m: Maybe<&2, String>, +k: String, +dir: String, +ns: String, acc: List<&2, Fe>) -> List<&2, Fe>:
  match m:
    case Some{p}:
      Fe{k, Pa.p.resolve(dir, p), ns} <> acc
    case None{}:
      acc

def fe.ds(ds: List<&2, C.Dcl>, +dir: String, +ns: String, acc: List<&2, Fe>) -> List<&2, Fe>:
  match ds:
    case Nil{}:
      acc
    case Con{C.DDef{+k, n, x, T, v, u, ffi, l, fl}, r}:
      fe.ds(r, dir, ns, fe.of(imp.c(ffi), k, dir, ns, acc))
    case Con{d, r}:
      fe.ds(r, dir, ns, acc)

def fe.fr(z: Bool, ds: List<&2, C.Dcl>, +p: String, +ns: String, acc: List<&2, Fe>) -> List<&2, Fe>:
  match z:
    case True{}:
      acc
    case False{}:
      fe.ds(ds, Pa.p.dir(p), ns, acc)

def fe.frs(frs: List<&2, Ld.Fr>, acc: List<&2, Fe>) -> List<&2, Fe>:
  match frs:
    case Nil{}:
      acc
    case Con{Ld.Fr{+p, +ns, al, ds, txt, fid}, r}:
      fe.frs(r, fe.fr(String.is_empty(p), ds, p, ns, acc))

def fe.read(fs: List<&2, Fe>, m: Map<&2, Cb.Ef>) -> IO(Map<&2, Cb.Ef>):
  match fs:
    case Nil{}:
      IO.pure(Map<&2, Cb.Ef>, m)
    case Con{Fe{+k, +path, +ns}, r}:
      do IO<Map<&2, Cb.Ef>>:
        s : Maybe<&2, List<&2, U32>> <- Ld.slurp(path)
        fe.read(r, Map.set(&2, Cb.Ef, m, k, Cb.Ef{path, ns, s}))

# `bend FILE -o out`: the effect sources read, then emit.ld
def emit.io(+ld: Ld.Ld, +base: String, +bc: V.Bc, +out: String) -> IO(V.Rn):
  do IO<V.Rn>:
    ef0 : Map<&2, Cb.Ef> <- fe.read(fe.frs(List.append(&2, Ld.Fr, V.bc.bf(bc), Ld.ld.files(ld)), Nil{}), Map.new(&2, Cb.Ef))
    ef : Map<&2, Cb.Ef> <- Nv.natives(Ld.ld.files(ld), ef0)
    return emit.ld(ld, base, bc, out, ef)

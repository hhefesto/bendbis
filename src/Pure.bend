import Base
import ./Core.bend as C
import ./Text.bend as T
import ./Lex.bend as L
import ./High.bend as H
import ./Show.bend as S
import ./Wnf.bend as W
import ./Check.bend as K
import ./Valid.bend as V
import ./Parse.bend as Ps
import ./PHelp.bend as X
import ./Cb.bend as Cb
import ./Load.bend as Ld

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Pure: comp.ts's main_pure (layer 6's Show), for a main that is not IO.
# main's type is walked into show defs, main.show0, main.show1, ... (one a
# type and its position, memoized by ty_key and the position), each taking
# its free fields erased and the value x, and printing it; main becomes
# main.showmain and a new main prints its value. The defs are written as
# Bend source, parsed into the book (main renamed there), each show def
# given its real type, and checked after the book (book_valid from done).
# As upstream, the C lane prints as it walks (IO.write), never building
# the text (main_pure's `whole` is the JS lane's, not ported).
#
# Where bendbis differs and no output shows it: comp.ts numbers the import
# aliases (_ns0, _ns1, ...) in the book's insertion order, a slot for
# names with no namespace too; bendbis numbers the namespaces in its maps'
# order. An alias is only read by the parse of the show defs, which
# resolves it to the namespace's names.

def MARK() -> U32:
  1073741824

# Names
# -----

# whether p is a prefix of s
def pre.of(p: String, s: String) -> Bool:
  match p s:
    case SNil{} _:
      True{}
    case SCon{a, pt} SNil{}:
      False{}
    case SCon{x, pt} SCon{y, st}:
      Bool.and(Char.is_eq(x, y), pre.of(pt, st))

# s.includes(p)
def str.has(+p: String, s: String) -> Bool:
  match s:
    case SNil{}:
      pre.of(p, SNil{})
    case SCon{+c, +t}:
      Bool.or(pre.of(p, SCon{c, t}), str.has(p, t))

def keys.has(ks: List<&2, String>, +p: String) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, r}:
      Bool.or(str.has(p, k), keys.has(r, p))

# main_pure's fresh: p, then p with "_" added while a key holds it
def fresh.go(fuel: Nat, z: Bool, +ks: List<&2, String>, +p: String) -> String:
  match fuel z:
    case _ False{}:
      p
    case 0n True{}:
      p
    case 1n+f True{}:
      +q = p ++ "_"
      fresh.go(f, keys.has(ks, q), ks, q)

def fresh(+ks: List<&2, String>, +p: String) -> String:
  fresh.go(4294967295n, keys.has(ks, p), ks, p)

def keys.td(m: Map<&2, W.Td>, acc: List<&2, String>) -> List<&2, String>:
  match m:
    case MTip{}:
      acc
    case MLeaf{k, v}:
      k <> acc
    case MNode{pos, lo, hi}:
      keys.td(lo, keys.td(hi, acc))

def keys.cr(m: Map<&2, W.Cr>, acc: List<&2, String>) -> List<&2, String>:
  match m:
    case MTip{}:
      acc
    case MLeaf{k, v}:
      k <> acc
    case MNode{pos, lo, hi}:
      keys.cr(lo, keys.cr(hi, acc))

def str.mem(xs: List<&2, String>, +s: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, r}:
      Bool.or(String.eq(x, s), str.mem(r, s))

def ns.put(z: Bool, +ns: String, +acc: List<&2, String>) -> List<&2, String>:
  match z:
    case True{}:
      Bool.pick(List<&2, String>, str.mem(acc, ns), acc, ns <> acc)
    case False{}:
      acc

# the namespaces the keys name (each key ns:name's ns, once)
def nss.go(ks: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match ks:
    case Nil{}:
      List.reverse(&2, String, acc)
    case Con{+k, r}:
      nss.go(r, ns.put(S.colon.has(k), S.colon.before(k), acc))

def ns.add(z: Bool, +ns: String, +acc: List<&2, String>) -> List<&2, String>:
  match z:
    case True{}:
      Bool.pick(List<&2, String>, str.mem(acc, ns), acc, ns <> acc)
    case False{}:
      acc

# the files' namespaces in load order ("" for a file of no namespace),
# each once and only if a key has it
def nss.fr(frs: List<&2, Ld.Fr>, +nk: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match frs:
    case Nil{}:
      acc
    case Con{f, r}:
      +ns = Ld.fr.ns(f)
      nss.fr(r, nk, ns.add(Bool.or(String.is_empty(ns), str.mem(nk, ns)), ns, acc))

def nss.rest(nk: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match nk:
    case Nil{}:
      acc
    case Con{+ns, r}:
      nss.rest(r, ns.add(True{}, ns, acc))

# main_pure's aliases' order: comp.ts's Set of the keys' namespaces in the
# book's insertion order (undefined, the slot of a key with no namespace,
# among them); here the files' load order, then any other key's namespace
def nss.of(frs: List<&2, Ld.Fr>, +nk: List<&2, String>) -> List<&2, String>:
  List.reverse(&2, String, nss.rest(nk, nss.fr(frs, nk, Nil{})))

# an alias a namespace (the slot of no namespace takes its number, no alias)
def al2.go(nss: List<&2, String>, +al: String, +i: U32) -> List<&2, S.Al2>:
  match nss:
    case Nil{}:
      Nil{}
    case Con{+ns, r}:
      +rest = al2.go(r, al, (i + 1 : U32))
      Bool.pick(List<&2, S.Al2>, String.is_empty(ns), rest, S.Al2{al ++ U32.show(i), ns} <> rest)

def all.go(nss: List<&2, String>, +al: String, +i: U32) -> List<&2, L.Al>:
  match nss:
    case Nil{}:
      Nil{}
    case Con{+ns, r}:
      +rest = all.go(r, al, (i + 1 : U32))
      Bool.pick(List<&2, L.Al>, String.is_empty(ns), rest, L.Al{al ++ U32.show(i), ns} <> rest)

def cat.sep(xs: List<&2, String>, +sep: String) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{x, Nil{}}:
      x
    case Con{x, r}:
      x ++ sep ++ cat.sep(r, sep)

def str.last(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{x, Nil{}}:
      x
    case Con{x, r}:
      str.last(r)

# v(m): a field's variable
def v.of(+m: U32) -> String:
  "v" ++ U32.show((m - MARK() : U32))

def vnames(ms: List<&2, U32>) -> List<&2, String>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{m, r}:
      v.of(m) <> vnames(r)

# Pieces
# ------

# seq's parts: none, a text (quoted as JSON.stringify does), or an
# expression and whether it is IO
type Pc is Data:
  PcNo{}
  PcStr{s: String}
  PcEx{s: String, io: Bool}

# adjacent texts join with ++
def sq.push(+s: String, io: Bool, acc: List<&2, Pc>) -> List<&2, Pc>:
  match io acc:
    case False{} Con{PcEx{l, False{}}, r}:
      PcEx{l ++ " ++ " ++ s, False{}} <> r
    case i a:
      PcEx{s, i} <> a

def sq.go(ps: List<&2, Pc>, acc: List<&2, Pc>) -> List<&2, Pc>:
  match ps:
    case Nil{}:
      List.reverse(&2, Pc, acc)
    case Con{PcNo{}, r}:
      sq.go(r, acc)
    case Con{PcStr{s}, r}:
      sq.go(r, sq.push(K.js.str(s), False{}, acc))
    case Con{PcEx{s, io}, r}:
      sq.go(r, sq.push(s, io, acc))

# a text is written (IO.write), an IO expression is run as it is
def sq.y(p: Pc) -> String:
  match p:
    case PcEx{s, True{}}:
      s
    case PcEx{s, False{}}:
      "IO.write(" ++ s ++ ")"
    case PcStr{s}:
      s
    case PcNo{}:
      ""

def sq.do(ys: List<&2, Pc>) -> String:
  match ys:
    case Nil{}:
      ""
    case Con{y, Nil{}}:
      "\n        " ++ sq.y(y)
    case Con{y, r}:
      "\n        Unit <- " ++ sq.y(y) ++ sq.do(r)

def sq.fin(ys: List<&2, Pc>) -> String:
  match ys:
    case Nil{}:
      "IO.write(\"\")"
    case Con{y, Nil{}}:
      sq.y(y)
    case zs:
      "do IO<Unit>:" ++ sq.do(zs)

# main_pure's seq
def seq(ps: List<&2, Pc>) -> String:
  sq.fin(sq.go(ps, Nil{}))

# main_pure's words: a word's value shown in place
def word.of(+k: String, +x: String) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, String.eq(k, "U32"), Some{"U32.show(" ++ x ++ ")"},
    Bool.pick(Maybe<&2, String>, String.eq(k, "F32"), Some{"F32.show.dot(F32.show(" ++ x ++ "))"},
      Bool.pick(Maybe<&2, String>, String.eq(k, "Nat"), Some{"Nat.show(" ++ x ++ ") ++ \"n\""},
        Bool.pick(Maybe<&2, String>, String.eq(k, "Char"), Some{"\"'\" ++ Char.quote(39, " ++ x ++ ") ++ \"'\""},
          Bool.pick(Maybe<&2, String>, String.eq(k, "String"), Some{"String.quote(" ++ x ++ ")"}, None{})))))

# a constructor's brackets: a tuple's, a list's, or a record's
def ctr.b(+k: String) -> String:
  Bool.pick(String, String.eq(k, "Tuple"), "(", Bool.pick(String, Bool.or(String.eq(k, "Con"), String.eq(k, "Nil")), "[", "{"))

def close.of(+b: String) -> String:
  Bool.pick(String, String.eq(b, "{"), "}", Bool.pick(String, String.eq(b, "["), "]", ")"))

def arm.open(+k: String, +b: String, +o: String) -> Pc:
  Bool.pick(Pc, String.eq(b, "{"), PcStr{S.name.key(k) ++ "{"}, Bool.pick(Pc, String.eq(o, b), PcNo{}, PcStr{b}))

def arm.close(+b: String, +o: String) -> Pc:
  Bool.pick(Pc, Bool.or(String.eq(b, "{"), Bool.not(String.eq(o, b))), PcStr{close.of(b)}, PcNo{})

def arm.sep(+j: U32, +b: String, +o: String) -> Pc:
  Bool.pick(Pc, Bool.pick(Bool, String.eq(b, "["), Bool.and(U32.is_eq(j, 0), String.eq(o, b)), U32.is_gt(j, 0)), PcStr{", "}, PcNo{})

def fld.ps(ps: List<&2, Pc>, +j: U32, +b: String, +o: String) -> List<&2, Pc>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, r}:
      arm.sep(j, b, o) <> p <> fld.ps(r, (j + 1 : U32), b, o)

# an arm's parts: its opening, each field's separator and piece, its close
def arm.ps(+k: String, +b: String, +o: String, ps: List<&2, Pc>) -> List<&2, Pc>:
  arm.open(k, b, o) <> List.append(&2, Pc, fld.ps(ps, 0, b, o), [arm.close(b, o)])

# a field's position for its piece: a tuple's or a list's tail continues
def fld.o(+j: U32, +b: String) -> String:
  Bool.pick(String, Bool.and(U32.is_eq(j, 1), Bool.not(String.eq(b, "{"))), b, "")

# Cells
# -----
#
# comp.ts's ty_wnf is bend.ts's term_wnf, which shares each argument and
# let value in a cell (a Var whose value it overwrites with the value's
# whnf when it is forced, a whnf's parts in cells again), and term_higher
# reduces an App only when its head is a Lam, not a cell. So what main_pure
# sees depends on what was forced before: a field's type that is a cell
# lowers to its whnf once a piece has forced it, and a Lam taken from a
# forced whnf's parts is a cell, so a constructor's B(fst) stays an App
# that reads fst. bendbis's checker runs term_wnf without cells (Wnf.bend:
# no answer of its depends on them); main_pure runs it with one store, from
# its start to its end, as comp.ts's calls do, and reads each term through
# the store before lowering it (term_lower follows a cell to its value).

# term_lower's view of a cell: the store's value, forced or raw. A work
# list over H (bendbis has no mutual recursion): each term, closure,
# environment and entry is read, then rebuilt from its parts.
type Rb is Data:
  BVal{k: String, i: U32, s: C.Sp}
  BLet{bs: List<&2, H.HB>, n: Nat, s: C.Sp}
  BTyp{s: C.Sp}
  BMin{s: C.Sp}
  BAll{q: C.Q, k: String, i: U32, s: C.Sp}
  BLam{k: String, i: U32, s: C.Sp, q: C.Q}
  BApp{s: C.Sp}
  BAdt{k: String, n: Nat, r: List<&2, String>, s: C.Sp}
  BCtr{k: String, n: Nat, s: C.Sp}
  BMat{k: String, s: C.Sp}
  BEql{s: C.Sp}
  BRwt{s: C.Sp}
  BAnn{s: C.Sp}
  BClH{i: U32, b: C.Tm}
  BClL{ms: List<&2, H.Bm>, b: C.Tm}
  BClExt{k: String, n: U32, m: Nat}
  BClRwt{s: C.Sp}
  BClK{}
  BClMat{tq: C.Q, n: U32, m: Nat, k: String, s: C.Sp}
  BEm{}
  BEvH{}
  BEvP{p: C.Pat}

type Rj is Data:
  RjH{h: H.H}
  RjV{k: String, i: U32, s: C.Sp, v: H.H, z: Bool}
  RjRead{}
  RjCl{c: H.Cl}
  RjEm{e: H.Em}
  RjEv{v: H.Ev}
  RjB{b: Rb}

type Rv is Data:
  RvH{h: H.H}
  RvCl{c: H.Cl}
  RvEm{e: H.Em}
  RvEv{v: H.Ev}

# the store, and the value a cell read last
type Rs is Type:
  Rs{h: H.H, cm: W.Cm}

def rd.rs(r: W.Rd) -> Rs:
  match r:
    case W.Rd{v, fs, cm}:
      Rs{v, cm}

def hjobs(hs: List<&2, H.H>, rest: List<&2, Rj>) -> List<&2, Rj>:
  match hs:
    case Nil{}:
      rest
    case Con{h, t}:
      RjH{h} <> hjobs(t, rest)

type Ph is Data:
  Ph{xs: List<&2, H.H>, vs: List<&2, Rv>}

def pop.hs(n: Nat, vs: List<&2, Rv>, acc: List<&2, H.H>) -> Ph:
  match n vs:
    case 0n ws:
      Ph{acc, ws}
    case 1n+p Con{RvH{h}, r}:
      pop.hs(p, r, h <> acc)
    case 1n+p Con{v, r}:
      pop.hs(p, r, acc)
    case 1n+p Nil{}:
      Ph{acc, Nil{}}

def rv.adt(p: Ph, k: String, rr: List<&2, String>, s: C.Sp) -> List<&2, Rv>:
  match p:
    case Ph{xs, ws}:
      RvH{H.HAdt{k, xs, rr, s}} <> ws

def rv.ctr(p: Ph, k: String, s: C.Sp) -> List<&2, Rv>:
  match p:
    case Ph{xs, ws}:
      RvH{H.HCtr{k, xs, s}} <> ws

def hb.zip(bs: List<&2, H.HB>, xs: List<&2, H.H>) -> List<&2, H.HB>:
  match bs xs:
    case Con{H.HB{k, i, q, v}, br} Con{x, xr}:
      H.HB{k, i, q, x} <> hb.zip(br, xr)
    case _ _:
      Nil{}

def rv.let(p: Ph, bs: List<&2, H.HB>, cl: H.Cl, s: C.Sp) -> List<&2, Rv>:
  match p:
    case Ph{xs, ws}:
      RvH{H.HLet{hb.zip(bs, xs), cl, s}} <> ws

def rv.ext(p: Ph, k: String, n: U32) -> List<&2, Rv>:
  match p:
    case Ph{xs, Con{RvH{t}, ws}}:
      RvCl{H.ClExt{t, k, n, xs}} <> ws
    case Ph{xs, ws}:
      ws

def rv.mat(p: Ph, tq: C.Q, n: U32, k: String, s: C.Sp) -> List<&2, Rv>:
  match p:
    case Ph{xs, Con{RvCl{cb}, Con{RvCl{tb}, ws}}}:
      RvCl{H.ClMat{tq, tb, cb, n, xs, k, s}} <> ws
    case Ph{xs, ws}:
      ws

def rv.hs(vs: List<&2, Rv>, acc: List<&2, H.H>) -> List<&2, H.H>:
  match vs:
    case Nil{}:
      acc
    case Con{RvH{h}, r}:
      rv.hs(r, h <> acc)
    case Con{v, r}:
      rv.hs(r, acc)

def rs.go(fuel: Nat, js: List<&2, Rj>, vs: List<&2, Rv>, st: Rs) -> W.Cxs:
  match fuel js vs st:
    case 0n _ ws Rs{h, cm}:
      W.Cxs{rv.hs(ws, Nil{}), cm}
    case _ Nil{} ws Rs{h, cm}:
      W.Cxs{rv.hs(ws, Nil{}), cm}
    case 1n+f Con{RjH{h}, r} ws s0:
      match h:
        case H.HVal{k, +i, sp, v}:
          rs.go(f, RjV{k, i, sp, v, W.is.cell(i)} <> r, ws, s0)
        case H.HLet{+bs, cl, sp}:
          rs.go(f, hjobs(W.hb.vals(bs), RjCl{cl} <> RjB{BLet{bs, List.length(&2, H.HB, bs), sp}} <> r), ws, s0)
        case H.HTyp{g, sp}:
          rs.go(f, RjH{g} <> RjB{BTyp{sp}} <> r, ws, s0)
        case H.HMin{a, b, sp}:
          rs.go(f, RjH{a} <> RjH{b} <> RjB{BMin{sp}} <> r, ws, s0)
        case H.HAll{q, k, i, A, cl, sp}:
          rs.go(f, RjH{A} <> RjCl{cl} <> RjB{BAll{q, k, i, sp}} <> r, ws, s0)
        case H.HLam{k, i, cl, sp, q}:
          rs.go(f, RjCl{cl} <> RjB{BLam{k, i, sp, q}} <> r, ws, s0)
        case H.HApp{a, b, sp}:
          rs.go(f, RjH{a} <> RjH{b} <> RjB{BApp{sp}} <> r, ws, s0)
        case H.HAdt{k, +xs, rr, sp}:
          rs.go(f, hjobs(xs, RjB{BAdt{k, List.length(&2, H.H, xs), rr, sp}} <> r), ws, s0)
        case H.HCtr{k, +xs, sp}:
          rs.go(f, hjobs(xs, RjB{BCtr{k, List.length(&2, H.H, xs), sp}} <> r), ws, s0)
        case H.HMat{k, a, m, sp}:
          rs.go(f, RjH{a} <> RjH{m} <> RjB{BMat{k, sp}} <> r, ws, s0)
        case H.HEql{a, b, T, sp}:
          rs.go(f, RjH{a} <> RjH{b} <> RjH{T} <> RjB{BEql{sp}} <> r, ws, s0)
        case H.HRwt{e, p, b, sp}:
          rs.go(f, RjH{e} <> RjH{p} <> RjH{b} <> RjB{BRwt{sp}} <> r, ws, s0)
        case H.HAnn{x, T, sp}:
          rs.go(f, RjH{x} <> RjH{T} <> RjB{BAnn{sp}} <> r, ws, s0)
        case o:
          rs.go(f, r, RvH{o} <> ws, s0)
    case 1n+f Con{RjV{k, +i, sp, +v, True{}}, r} ws Rs{h, cm}:
      rs.go(f, RjRead{} <> r, ws, rd.rs(W.cell.read(cm, i, v)))
    case 1n+f Con{RjV{k, i, sp, v, False{}}, r} ws s0:
      rs.go(f, RjH{v} <> RjB{BVal{k, i, sp}} <> r, ws, s0)
    case 1n+f Con{RjRead{}, r} ws Rs{h, cm}:
      rs.go(f, RjH{h} <> r, ws, Rs{H.HQnt{C.NoSp{}}, cm})
    case 1n+f Con{RjCl{c}, r} ws s0:
      match c:
        case H.ClH{ev, i, b}:
          rs.go(f, RjEm{ev} <> RjB{BClH{i, b}} <> r, ws, s0)
        case H.ClL{ev, ms, b}:
          rs.go(f, RjEm{ev} <> RjB{BClL{ms, b}} <> r, ws, s0)
        case H.ClExt{t, k, n, +xs}:
          rs.go(f, RjH{t} <> hjobs(xs, RjB{BClExt{k, n, List.length(&2, H.H, xs)}} <> r), ws, s0)
        case H.ClRwt{a, T, sp}:
          rs.go(f, RjH{a} <> RjH{T} <> RjB{BClRwt{sp}} <> r, ws, s0)
        case H.ClK{t}:
          rs.go(f, RjH{t} <> RjB{BClK{}} <> r, ws, s0)
        case H.ClMat{tq, tb, cb, n, +xs, k, sp}:
          rs.go(f, RjCl{tb} <> RjCl{cb} <> hjobs(xs, RjB{BClMat{tq, n, List.length(&2, H.H, xs), k, sp}} <> r), ws, s0)
        case H.ClO{ps, b}:
          rs.go(f, r, RvCl{H.ClO{ps, b}} <> ws, s0)
        case H.ClEta{t, B, n}:
          rs.go(f, r, RvCl{H.ClEta{t, B, n}} <> ws, s0)
    case 1n+f Con{RjEm{e}, r} ws s0:
      match e:
        case H.EmTip{}:
          rs.go(f, r, RvEm{H.EmTip{}} <> ws, s0)
        case H.EmBin{v, l, rr}:
          rs.go(f, RjEv{v} <> RjEm{l} <> RjEm{rr} <> RjB{BEm{}} <> r, ws, s0)
    case 1n+f Con{RjEv{v}, r} ws s0:
      match v:
        case H.EvNo{}:
          rs.go(f, r, RvEv{H.EvNo{}} <> ws, s0)
        case H.EvH{h}:
          rs.go(f, RjH{h} <> RjB{BEvH{}} <> r, ws, s0)
        case H.EvP{p, ev}:
          rs.go(f, RjEm{ev} <> RjB{BEvP{p}} <> r, ws, s0)
    case 1n+f Con{RjB{BVal{k, i, sp}}, r} Con{RvH{v}, wr} s0:
      rs.go(f, r, RvH{H.HVal{k, i, sp, v}} <> wr, s0)
    case 1n+f Con{RjB{BTyp{sp}}, r} Con{RvH{g}, wr} s0:
      rs.go(f, r, RvH{H.HTyp{g, sp}} <> wr, s0)
    case 1n+f Con{RjB{BMin{sp}}, r} Con{RvH{b}, Con{RvH{a}, wr}} s0:
      rs.go(f, r, RvH{H.HMin{a, b, sp}} <> wr, s0)
    case 1n+f Con{RjB{BAll{q, k, i, sp}}, r} Con{RvCl{cl}, Con{RvH{A}, wr}} s0:
      rs.go(f, r, RvH{H.HAll{q, k, i, A, cl, sp}} <> wr, s0)
    case 1n+f Con{RjB{BLam{k, i, sp, q}}, r} Con{RvCl{cl}, wr} s0:
      rs.go(f, r, RvH{H.HLam{k, i, cl, sp, q}} <> wr, s0)
    case 1n+f Con{RjB{BApp{sp}}, r} Con{RvH{b}, Con{RvH{a}, wr}} s0:
      rs.go(f, r, RvH{H.HApp{a, b, sp}} <> wr, s0)
    case 1n+f Con{RjB{BAdt{k, n, rr, sp}}, r} ws s0:
      rs.go(f, r, rv.adt(pop.hs(n, ws, Nil{}), k, rr, sp), s0)
    case 1n+f Con{RjB{BCtr{k, n, sp}}, r} ws s0:
      rs.go(f, r, rv.ctr(pop.hs(n, ws, Nil{}), k, sp), s0)
    case 1n+f Con{RjB{BMat{k, sp}}, r} Con{RvH{m}, Con{RvH{a}, wr}} s0:
      rs.go(f, r, RvH{H.HMat{k, a, m, sp}} <> wr, s0)
    case 1n+f Con{RjB{BEql{sp}}, r} Con{RvH{T}, Con{RvH{b}, Con{RvH{a}, wr}}} s0:
      rs.go(f, r, RvH{H.HEql{a, b, T, sp}} <> wr, s0)
    case 1n+f Con{RjB{BRwt{sp}}, r} Con{RvH{b}, Con{RvH{p}, Con{RvH{e}, wr}}} s0:
      rs.go(f, r, RvH{H.HRwt{e, p, b, sp}} <> wr, s0)
    case 1n+f Con{RjB{BAnn{sp}}, r} Con{RvH{T}, Con{RvH{x}, wr}} s0:
      rs.go(f, r, RvH{H.HAnn{x, T, sp}} <> wr, s0)
    case 1n+f Con{RjB{BLet{bs, n, sp}}, r} Con{RvCl{cl}, wr} s0:
      rs.go(f, r, rv.let(pop.hs(n, wr, Nil{}), bs, cl, sp), s0)
    case 1n+f Con{RjB{BClH{i, b}}, r} Con{RvEm{ev}, wr} s0:
      rs.go(f, r, RvCl{H.ClH{ev, i, b}} <> wr, s0)
    case 1n+f Con{RjB{BClL{ms, b}}, r} Con{RvEm{ev}, wr} s0:
      rs.go(f, r, RvCl{H.ClL{ev, ms, b}} <> wr, s0)
    case 1n+f Con{RjB{BClExt{k, n, m}}, r} ws s0:
      rs.go(f, r, rv.ext(pop.hs(m, ws, Nil{}), k, n), s0)
    case 1n+f Con{RjB{BClRwt{sp}}, r} Con{RvH{T}, Con{RvH{a}, wr}} s0:
      rs.go(f, r, RvCl{H.ClRwt{a, T, sp}} <> wr, s0)
    case 1n+f Con{RjB{BClK{}}, r} Con{RvH{t}, wr} s0:
      rs.go(f, r, RvCl{H.ClK{t}} <> wr, s0)
    case 1n+f Con{RjB{BClMat{tq, n, m, k, sp}}, r} ws s0:
      rs.go(f, r, rv.mat(pop.hs(m, ws, Nil{}), tq, n, k, sp), s0)
    case 1n+f Con{RjB{BEm{}}, r} Con{RvEm{rr}, Con{RvEm{l}, Con{RvEv{v}, wr}}} s0:
      rs.go(f, r, RvEm{H.EmBin{v, l, rr}} <> wr, s0)
    case 1n+f Con{RjB{BEvH{}}, r} Con{RvH{h}, wr} s0:
      rs.go(f, r, RvEv{H.EvH{h}} <> wr, s0)
    case 1n+f Con{RjB{BEvP{p}}, r} Con{RvEm{ev}, wr} s0:
      rs.go(f, r, RvEv{H.EvP{p, ev}} <> wr, s0)
    case 1n+f Con{j, r} ws s0:
      rs.go(f, r, ws, s0)

# each of hs as term_lower reads it through the store
def res.list(cm: W.Cm, hs: List<&2, H.H>) -> W.Cxs:
  rs.go(4294967295n, hjobs(hs, Nil{}), Nil{}, Rs{H.HQnt{C.NoSp{}}, cm})

# the walk's store, and what its last step answered: a term (a whnf, a
# filled telescope) or terms read through the store
type St is Type:
  St{h: H.H, hs: List<&2, H.H>, cm: W.Cm}

def st.of(cm: W.Cm) -> St:
  St{H.HQnt{C.NoSp{}}, Nil{}, cm}

def st.cx(r: W.Cx) -> St:
  match r:
    case W.Cx{h, cm}:
      St{h, Nil{}, cm}

def st.cxs(r: W.Cxs) -> St:
  match r:
    case W.Cxs{hs, cm}:
      St{H.HQnt{C.NoSp{}}, hs, cm}

def st.res(s0: St, hs: List<&2, H.H>) -> St:
  match s0:
    case St{h, x, cm}:
      st.cxs(res.list(cm, hs))

# ty_wnf: term_wnf, and a rewrite's body
def tyc.go(fuel: Nat, +w: W.W, r: W.Cx) -> W.Cx:
  match fuel r:
    case 0n q:
      q
    case 1n+f W.Cx{H.HRwt{e, p, b, sp}, cm}:
      tyc.go(f, w, W.wnf.c(w, cm, b))
    case 1n+f q:
      q

def st.wnf(+w: W.W, s0: St, t: H.H) -> St:
  match s0:
    case St{h, hs, cm}:
      st.cx(tyc.go(4294967295n, w, W.wnf.c(w, cm, t)))

# tele_open of the last term: its whnf, an All if it binds one more
def st.open(+w: W.W, s0: St) -> St:
  match s0:
    case St{h, hs, cm}:
      st.cx(W.wnf.c(w, cm, h))

# tele_fill: each argument for the next binder, the telescope's whnf
# (z: taken) before each
def tfc.go(fuel: Nat, +w: W.W, xs: List<&2, H.H>, z: Bool, r: W.Cx) -> W.Cx:
  match fuel xs z r:
    case _ Nil{} _ q:
      q
    case 0n _ _ q:
      q
    case 1n+f Con{x, t} False{} W.Cx{h, cm}:
      tfc.go(f, w, Con{x, t}, True{}, W.wnf.c(w, cm, h))
    case 1n+f Con{x, t} True{} W.Cx{H.HAll{q, k, i, A, cl, sp}, cm}:
      tfc.go(f, w, t, False{}, W.Cx{W.apc(W.w.real(w), cl, x), cm})
    case 1n+f Con{x, t} True{} q:
      q

def st.fill(+w: W.W, s0: St, T: H.H, xs: List<&2, H.H>) -> St:
  match s0:
    case St{h, hs, cm}:
      st.cx(tfc.go(4294967295n, w, xs, False{}, W.Cx{T, cm}))

# ty_all(t).B(x)
def allb.at(+w: W.W, r: W.Cx, x: H.H) -> W.Cx:
  match r:
    case W.Cx{H.HAll{q, k, i, A, cl, sp}, cm}:
      W.Cx{W.apc(W.w.real(w), cl, x), cm}
    case o:
      o

def allb.c(+w: W.W, cm: W.Cm, t: H.H, x: H.H) -> W.Cx:
  allb.at(w, W.wnf.c(w, cm, t), x)

def allb2.at(+w: W.W, r: W.Cx, y: H.H) -> W.Cx:
  match r:
    case W.Cx{h, cm}:
      allb.c(w, cm, h, y)

# ty_all(ty_all(T).B(E)).B(DUMMY): Array.to_list's List<E>
def st.tolist(+w: W.W, s0: St, T: H.H, E: H.H) -> St:
  match s0:
    case St{h, hs, cm}:
      st.cx(allb2.at(w, allb.c(w, cm, T, E), Cb.DUMMY()))

# Fields
# ------

def u32.mem(xs: List<&2, U32>, +x: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, r}:
      Bool.or(U32.is_eq(x, y), u32.mem(r, x))

def mark.add(z: Bool, +j: U32, +acc: List<&2, U32>) -> List<&2, U32>:
  match z:
    case True{}:
      Bool.pick(List<&2, U32>, u32.mem(acc, j), acc, j <> acc)
    case False{}:
      acc

# the fields' variables (MARK and up) a lowered term reads
def tm.marks(fuel: Nat, ts: List<&2, C.Tm>, acc: List<&2, U32>) -> List<&2, U32>:
  match fuel ts:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+f Con{t, r}:
      match t:
        case C.TVar{k, +j, s}:
          tm.marks(f, r, mark.add(U32.is_ge(j, MARK()), j, acc))
        case C.TVr{k, +j, s, x}:
          tm.marks(f, r, mark.add(U32.is_ge(j, MARK()), j, acc))
        case C.TSub{j, v, b, s}:
          tm.marks(f, b <> r, acc)
        case C.TLet{bs, b, s}:
          tm.marks(f, List.append(&2, C.Tm, C.bnd.vals(bs), b <> r), acc)
        case C.TTyp{g, s}:
          tm.marks(f, g <> r, acc)
        case C.TMin{a, b, s}:
          tm.marks(f, a <> b <> r, acc)
        case C.TAll{q, k, j, A, B, s}:
          tm.marks(f, A <> B <> r, acc)
        case C.TLam{k, j, b, s, q}:
          tm.marks(f, b <> r, acc)
        case C.TApp{a, b, s}:
          tm.marks(f, a <> b <> r, acc)
        case C.TAdt{k, xs, rs, s}:
          tm.marks(f, List.append(&2, C.Tm, xs, r), acc)
        case C.TCtr{k, xs, s}:
          tm.marks(f, List.append(&2, C.Tm, xs, r), acc)
        case C.TMat{k, h, b, s}:
          tm.marks(f, h <> b <> r, acc)
        case C.TEql{a, b, A, s}:
          tm.marks(f, a <> b <> A <> r, acc)
        case C.TRwt{e, p, b, s}:
          tm.marks(f, e <> p <> b <> r, acc)
        case C.TAnn{x, A, s}:
          tm.marks(f, x <> A <> r, acc)
        case _:
          tm.marks(f, r, acc)

def marks.of(t: H.H) -> List<&2, U32>:
  tm.marks(4294967295n, [K.low(t, 0)], Nil{})

def dom.get(+fs: Map<&2, Cb.Dom>, +m: U32) -> Cb.Dom:
  C.mp.get(Cb.Dom, Cb.Dom{C.QN{}, "", Cb.DUMMY()}, fs, U32.show(m))

def dom.A(d: Cb.Dom) -> H.H:
  match d:
    case Cb.Dom{q, k, A}:
      A
# the fields' types as term_lower reads them (through the store), by number
def rmap.go(ts: List<&2, H.H>, +i: U32, m: Map<&2, H.H>) -> Map<&2, H.H>:
  match ts:
    case Nil{}:
      m
    case Con{t, r}:
      rmap.go(r, (i + 1 : U32), Map.set(&2, H.H, m, U32.show(i), t))

def rmap(ts: List<&2, H.H>) -> Map<&2, H.H>:
  rmap.go(ts, MARK(), Map.new(&2, H.H))

# every field's type, in order
def doms.all.go(n: Nat, +fs: Map<&2, Cb.Dom>, +i: U32) -> List<&2, H.H>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      dom.A(dom.get(fs, i)) <> doms.all.go(p, fs, (i + 1 : U32))

def doms.all(+fs: Map<&2, Cb.Dom>, +nf: U32) -> List<&2, H.H>:
  doms.all.go(U32.to_nat(nf), fs, MARK())

# the types of the fields ms
def doms.As(ms: List<&2, U32>, +fs: Map<&2, Cb.Dom>) -> List<&2, H.H>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{+m, r}:
      dom.A(dom.get(fs, m)) <> doms.As(r, fs)

# main_pure's free: the fields a type reads, and the ones their types read
# (rm: the fields' types read through the store)
def free.go(fuel: Nat, todo: List<&2, U32>, +rm: Map<&2, H.H>, +acc: List<&2, U32>) -> List<&2, U32>:
  match fuel todo:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+f Con{+m, +r}:
      +seen = u32.mem(acc, m)
      free.go(f, Bool.pick(List<&2, U32>, seen, r, List.append(&2, U32, marks.of(C.mp.get(H.H, Cb.DUMMY(), rm, U32.show(m))), r)), rm, Bool.pick(List<&2, U32>, seen, acc, m <> acc))

def ins(+x: U32, xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      [x]
    case Con{+y, +r}:
      Bool.pick(List<&2, U32>, U32.is_le(x, y), x <> y <> r, y <> ins(x, r))

def sort(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{x, r}:
      sort(r, ins(x, acc))

def free.of(t: H.H, +rm: Map<&2, H.H>) -> List<&2, U32>:
  sort(free.go(4294967295n, marks.of(t), rm, Nil{}), Nil{})

# show's T: each free field erased (bound at its own variable's index, so
# its readers need no renaming), then x: t, returning IO(Unit); As and t
# read through the store
def tt.at(d: Cb.Dom, +m: U32, A: H.H, B: C.Tm) -> C.Tm:
  match d:
    case Cb.Dom{q, k, A0}:
      C.TAll{C.QN{}, k, m, K.low(A, 0), B, C.NoSp{}}

def tt.of(ms: List<&2, U32>, +fs: Map<&2, Cb.Dom>, As: List<&2, H.H>, t: H.H, +ret: H.H) -> C.Tm:
  match ms As:
    case Con{+m, r} Con{A, Ar}:
      tt.at(dom.get(fs, m), m, A, tt.of(r, fs, Ar, t, ret))
    case _ _:
      C.TAll{C.QL{}, "x", (MARK() - 1 : U32), K.low(t, 0), K.low(ret, 0), C.NoSp{}}

# The walk
# --------

# a show def's name and type, in the order made
type Dt is Data:
  Dt{k: String, T: H.H}

# the walk's state: the fields (by number) and their count, the show defs
# by key and their count, the defs made (newest first), the source's defs
# (newest first), and the checker's state term_check_kind runs on
type Ms is Data:
  Ms{fs: Map<&2, Cb.Dom>, nf: U32, dm: Map<&2, String>, nd: U32, dl: List<&2, Dt>, src: List<&2, String>, ks: K.Ks}

def ms.fs(m: Ms) -> Map<&2, Cb.Dom>:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      fs

def ms.nf(m: Ms) -> U32:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      nf

def ms.dm(m: Ms) -> Map<&2, String>:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      dm

def ms.nd(m: Ms) -> U32:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      nd

def ms.ks(m: Ms) -> K.Ks:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      ks

def ms.dl(m: Ms) -> List<&2, Dt>:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      dl

def ms.srcs(m: Ms) -> List<&2, String>:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      src

def ms.fld(m: Ms, d: Cb.Dom) -> Ms:
  match m:
    case Ms{fs, +nf, dm, nd, dl, src, ks}:
      Ms{Map.set(&2, Cb.Dom, fs, U32.show((MARK() + nf : U32)), d), (nf + 1 : U32), dm, nd, dl, src, ks}

def ms.def(m: Ms, +key: String, +name: String, T: H.H) -> Ms:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      Ms{fs, nf, Map.set(&2, String, dm, key, name), (nd + 1 : U32), Dt{name, T} <> dl, src, ks}

def ms.src(m: Ms, s: String) -> Ms:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      Ms{fs, nf, dm, nd, dl, s <> src, ks}

def ms.with.ks(m: Ms, k: K.Ks) -> Ms:
  match m:
    case Ms{fs, nf, dm, nd, dl, src, ks}:
      Ms{fs, nf, dm, nd, dl, src, k}

# what the walk reads: the book, the defs' prefix, the file names are shown
# for, IO.print's return type, Array.to_list's type, main's type
type Me is Data:
  Me{w: W.W, pre: String, fl: S.Fl, ret: H.H, tol: H.H, mT: H.H}

def me.w(e: Me) -> W.W:
  match e:
    case Me{w, pre, fl, ret, tol, mT}:
      w

def me.pre(e: Me) -> String:
  match e:
    case Me{w, pre, fl, ret, tol, mT}:
      pre

def me.fl(e: Me) -> S.Fl:
  match e:
    case Me{w, pre, fl, ret, tol, mT}:
      fl

def me.ret(e: Me) -> H.H:
  match e:
    case Me{w, pre, fl, ret, tol, mT}:
      ret

def me.tol(e: Me) -> H.H:
  match e:
    case Me{w, pre, fl, ret, tol, mT}:
      tol

def me.refuse(e: Me) -> String:
  match e:
    case Me{w, pre, fl, ret, tol, mT}:
      "main's type " ++ S.term.show(S.NoFl{}, K.low(mT, 0), 0, Nil{}) ++ " cannot be printed (a function, a Type, an erased or dependent field)"

# ty_all(t).B(x)
def to.b(+w: W.W, o: Cb.To, x: H.H) -> H.H:
  match o:
    case Cb.ToAll{q, k, A, cl}:
      W.apc(W.w.real(w), cl, x)
    case Cb.ToEnd{r}:
      r

def all.b(+w: W.W, t: H.H, x: H.H) -> H.H:
  to.b(w, Cb.tele.open(w, t), x)

# term_check_kind's answer, as data: whether E is Data, and the state
type Dj is Data:
  DjYes{ks: K.Ks}
  DjNo{ks: K.Ks}

def dj.of(r: K.KR<K.KV>, ks0: K.Ks) -> Dj:
  match r:
    case K.KOk{v, st}:
      DjYes{st}
    case K.KErr{e}:
      DjNo{ks0}

# what a show def's body waits for: its arms, an Array of Data read in
# place, or another Array shown as a List
type Mk is Data:
  MkArms{n: Nat}
  MkData{e: String}
  MkList{e: String}

# an answer: a show def's name, a piece, an arm's text
type Mv is Data:
  MvName{s: String}
  MvPc{p: Pc}
  MvArm{s: String}

type Pop is Data:
  Pop{xs: List<&2, String>, vs: List<&2, Mv>}

type PopP is Data:
  PopP{ps: List<&2, Pc>, vs: List<&2, Mv>}

# comp.ts's show and piece, as jobs (Bend has no mutual recursion), in
# comp.ts's order: fields are numbered and defs named and pushed as there.
# A job that reads a whnf, a filled telescope or terms read through the
# store finds it in the walk's St, which the job before it left.
type Mj is Data:
  MjPiece{cs: List<&2, U32>, t: H.H, o: String, xs: List<&2, String>}
  MjPieceU{cs: List<&2, U32>, t: H.H, o: String, xs: List<&2, String>}
  MjPieceW{w: Maybe<&2, String>, cs: List<&2, U32>, t: H.H, o: String, xs: List<&2, String>}
  MjPieceFin{xs: List<&2, String>}
  MjShow{ms: List<&2, U32>, t: H.H, o: String}
  MjShowR{ms: List<&2, U32>, t: H.H, o: String}
  MjShowK{key: String, hit: Maybe<&2, String>, T: H.H, ms: List<&2, U32>, t: H.H, o: String}
  MjShowA{name: String, ms: List<&2, U32>, o: String}
  MjShowB{name: String, ms: List<&2, U32>, k: String, x: List<&2, H.H>, arr: Bool, op: Bool, td: W.Td, o: String}
  MjShowE{name: String, ms: List<&2, U32>, E: H.H}
  MjShowD{name: String, ms: List<&2, U32>, E: H.H, e: String, dj: Dj}
  MjShowL{name: String, ms: List<&2, U32>, e: String}
  MjDataE{name: String, e: String}
  MjShowFin{name: String, ms: List<&2, U32>, mk: Mk}
  MjShowP{name: String, ms: List<&2, U32>, p: Pop}
  MjArm{c: W.Cr, x: List<&2, H.H>, o: String}
  MjOpen{k: String, n: U32, b: String, o: String, fs: List<&2, U32>}
  MjFld{j: U32, m: U32, b: String}
  MjFldD{d: Cb.Dom, j: U32, m: U32, b: String}
  MjFldR{A: H.H, j: U32, m: U32, b: String}
  MjArmFin{k: String, fl: List<&2, U32>, b: String, o: String}
  MjArmP{k: String, fl: List<&2, U32>, b: String, o: String, p: PopP}

type Mr is Data:
  MrOk{vs: List<&2, Mv>, ms: Ms}
  MrErr{m: String}

def arms.pop(n: Nat, vs: List<&2, Mv>, acc: List<&2, String>) -> Pop:
  match n vs:
    case 0n ws:
      Pop{acc, ws}
    case 1n+p Con{MvArm{s}, r}:
      arms.pop(p, r, s <> acc)
    case 1n+p Con{v, r}:
      arms.pop(p, r, acc)
    case 1n+p Nil{}:
      Pop{acc, Nil{}}

def pcs.pop(n: Nat, vs: List<&2, Mv>, acc: List<&2, Pc>) -> PopP:
  match n vs:
    case 0n ws:
      PopP{acc, ws}
    case 1n+p Con{MvPc{x}, r}:
      pcs.pop(p, r, x <> acc)
    case 1n+p Con{v, r}:
      pcs.pop(p, r, acc)
    case 1n+p Nil{}:
      PopP{acc, Nil{}}

def arms.jobs(cs: List<&2, W.Cr>, +x: List<&2, H.H>, +o: String) -> List<&2, Mj>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, r}:
      MjArm{c, x, o} <> arms.jobs(r, x, o)

def fld.jobs(fl: List<&2, U32>, +j: U32, +b: String) -> List<&2, Mj>:
  match fl:
    case Nil{}:
      Nil{}
    case Con{m, r}:
      MjFld{j, m, b} <> fld.jobs(r, (j + 1 : U32), b)

def heads(ms: List<&2, U32>) -> String:
  match ms:
    case Nil{}:
      ""
    case Con{m, r}:
      "-" ++ v.of(m) ++ ": Unit, " ++ heads(r)

def def.head(+name: String, ms: List<&2, U32>) -> String:
  "def " ++ name ++ "(" ++ heads(ms) ++ "x: Unit) -> IO(Unit):\n  "

def mp.go(fuel: Nat, +me: Me, js: List<&2, Mj>, vs: List<&2, Mv>, +ms: Ms, st: St) -> Mr:
  match fuel js vs st:
    case 0n _ _ _:
      MrErr{"bendbis: main_pure ran out of fuel"}
    case _ Nil{} ws _:
      MrOk{ws, ms}

    # piece: a word or an equality shown in place, any other type by its
    # show def applied to the fields it reads and the value (ty_wnf forces
    # t if t is a cell)
    case 1n+f Con{MjPiece{cs, +t, o, xs}, r} ws s0:
      mp.go(f, me, MjPieceU{cs, t, o, xs} <> r, ws, ms, st.wnf(me.w(me), s0, t))
    case 1n+f Con{MjPieceU{cs, t, o, xs}, r} ws St{H.HEql{a, b, A, sp}, hs, cm}:
      mp.go(f, me, r, MvPc{PcEx{"\"{==}\"", False{}}} <> ws, ms, st.of(cm))
    case 1n+f Con{MjPieceU{cs, t, o, +xs}, r} ws St{H.HAdt{+k, x, rr, sp}, hs, cm}:
      mp.go(f, me, MjPieceW{word.of(k, str.last(xs)), cs, t, o, xs} <> r, ws, ms, st.of(cm))
    case 1n+f Con{MjPieceU{cs, t, o, xs}, r} ws s0:
      mp.go(f, me, MjShow{cs, t, o} <> MjPieceFin{xs} <> r, ws, ms, s0)
    case 1n+f Con{MjPieceW{Some{w}, cs, t, o, xs}, r} ws s0:
      mp.go(f, me, r, MvPc{PcEx{w, False{}}} <> ws, ms, s0)
    case 1n+f Con{MjPieceW{None{}, cs, t, o, xs}, r} ws s0:
      mp.go(f, me, MjShow{cs, t, o} <> MjPieceFin{xs} <> r, ws, ms, s0)
    case 1n+f Con{MjPieceFin{xs}, r} Con{MvName{n}, wr} s0:
      mp.go(f, me, r, MvPc{PcEx{n ++ "(" ++ cat.sep(xs, ", ") ++ ")", True{}}} <> wr, ms, s0)

    # show: a type at a position once (ty_key's), named pre + its count; T
    # lowers t and its fields' types as the store has them now
    case 1n+f Con{MjShow{+cs, +t, o}, r} ws s0:
      mp.go(f, me, MjShowR{cs, t, o} <> r, ws, ms, st.res(s0, t <> doms.As(cs, ms.fs(ms))))
    case 1n+f Con{MjShowR{+cs, t, +o}, r} ws St{h, Con{t2, As}, cm}:
      +T = V.hi(Nil{}, tt.of(cs, ms.fs(ms), As, t2, me.ret(me)))
      +key = K.tkey([T]) ++ o
      mp.go(f, me, MjShowK{key, C.mp.find(String, ms.dm(ms), key), T, cs, t, o} <> r, ws, ms, st.of(cm))
    case 1n+f Con{MjShowK{key, Some{n}, T, cs, t, o}, r} ws s0:
      mp.go(f, me, r, MvName{n} <> ws, ms, s0)
    case 1n+f Con{MjShowK{+key, None{}, T, cs, t, o}, r} ws s0:
      +name = me.pre(me) ++ U32.show(ms.nd(ms))
      mp.go(f, me, MjShowA{name, cs, o} <> r, ws, ms.def(ms, key, name, T), st.wnf(me.w(me), s0, t))
    case 1n+f Con{MjShowA{name, cs, o}, r} ws St{H.HAdt{+k, x, rr, sp}, hs, cm}:
      mp.go(f, me, MjShowB{name, cs, k, x, String.eq(k, "Array"), String.eq(k, "IO.OP"), W.td.get(W.w.real(me.w(me)), k), o} <> r, ws, ms, st.of(cm))
    case 1n+f Con{MjShowA{name, cs, o}, r} ws s0:
      MrErr{me.refuse(me)}

    # an Array: of Data (term_check_kind, on E read through the store: the
    # checker makes no cells), read in place by index (Array.write and name + e);
    # another, shown as Array.to_list's List
    case 1n+f Con{MjShowB{name, cs, k, Con{+E, xr}, True{}, op, t, o}, r} ws s0:
      mp.go(f, me, MjShowE{name, cs, E} <> r, ws, ms, st.res(s0, [E]))
    case 1n+f Con{MjShowE{+name, cs, +E}, r} ws St{h, Con{+E2, hr}, cm}:
      +e = S.term.show(me.fl(me), K.low(E2, 0), 0, Nil{})
      +ks = ms.ks(ms)
      mp.go(f, me, MjShowD{name, cs, E, e, dj.of(K.ck(K.JKind{K.Lhs{E2, 0, name, Nil{}, False{}, 0}, E2, C.QM{}, "", K.CxTip{}, 0, C.NoSp{}})(ks), ks)} <> r, ws, ms, st.of(cm))
    case 1n+f Con{MjShowD{+name, cs, E, +e, DjYes{ks}}, r} ws s0:
      mp.go(f, me, MjPiece{Nil{}, E, "", ["y"]} <> MjDataE{name, e} <> MjShowFin{name, cs, MkData{e}} <> r, ws, ms.with.ks(ms, ks), s0)
    case 1n+f Con{MjShowD{name, cs, E, e, DjNo{ks}}, r} ws s0:
      mp.go(f, me, MjShowL{name, cs, e} <> r, ws, ms.with.ks(ms, ks), st.tolist(me.w(me), s0, me.tol(me), E))
    case 1n+f Con{MjShowL{+name, cs, +e}, r} ws St{h, hs, cm}:
      mp.go(f, me, MjShow{Nil{}, h, ""} <> MjShowFin{name, cs, MkList{e}} <> r, ws, ms, st.of(cm))
    case 1n+f Con{MjDataE{name, e}, r} Con{MvPc{p}, wr} s0:
      mp.go(f, me, r, wr, ms.src(ms, "def " ++ name ++ "e(s: String, y: " ++ e ++ ") -> IO(Unit):\n  " ++ seq([PcEx{"s", False{}}, p])), s0)

    # a datatype (no IO.OP): an arm a constructor
    case 1n+f Con{MjShowB{+name, cs, k, +x, False{}, False{}, W.TdAdt{n, g, T, +ctrs, b}, +o}, r} ws s0:
      mp.go(f, me, List.append(&2, Mj, arms.jobs(ctrs, x, o), MjShowFin{name, cs, MkArms{List.length(&2, W.Cr, ctrs)}} <> r), ws, ms, s0)
    case 1n+f Con{MjShowB{name, cs, k, x, a, op, t, o}, r} ws s0:
      MrErr{me.refuse(me)}

    # the def: its fields erased, then x
    case 1n+f Con{MjShowFin{name, cs, MkArms{n}}, r} ws s0:
      mp.go(f, me, MjShowP{name, cs, arms.pop(n, ws, Nil{})} <> r, Nil{}, ms, s0)
    case 1n+f Con{MjShowP{+name, cs, Pop{xs, wr}}, r} ws s0:
      mp.go(f, me, r, MvName{name} <> wr, ms.src(ms, def.head(name, cs) ++ "match x:\n" ++ cat.sep(xs, "\n")), s0)
    case 1n+f Con{MjShowFin{+name, cs, MkData{e}}, r} ws s0:
      mp.go(f, me, r, MvName{name} <> ws, ms.src(ms, def.head(name, cs) ++ "Array.write(~" ++ e ++ ", ~" ++ name ++ "e, x)"), s0)
    case 1n+f Con{MjShowFin{+name, cs, MkList{e}}, r} Con{MvName{n2}, wr} s0:
      mp.go(f, me, r, MvName{name} <> wr, ms.src(ms, def.head(name, cs) ++ n2 ++ "(Array.to_list(~" ++ e ++ ", x))"), s0)

    # an arm: the constructor's telescope filled with the datatype's
    # arguments, each binder opened as a field MARK + n, its own (the last
    # c.n) each a piece
    case 1n+f Con{MjArm{W.Cr{+k, n, T, fc}, x, o}, r} ws s0:
      mp.go(f, me, MjOpen{k, n, ctr.b(k), o, Nil{}} <> r, ws, ms, st.open(me.w(me), st.fill(me.w(me), s0, T, x)))
    case 1n+f Con{MjOpen{k, n, b, o, fs}, r} ws St{H.HAll{q, +ak, i, A, cl, sp}, hs, cm}:
      +m = (MARK() + ms.nf(ms) : U32)
      mp.go(f, me, MjOpen{k, n, b, o, m <> fs} <> r, ws, ms.fld(ms, Cb.Dom{q, ak, A}), st.open(me.w(me), St{W.apc(W.w.real(me.w(me)), cl, H.HVar{ak, m, C.NoSp{}}), Nil{}, cm}))
    case 1n+f Con{MjOpen{k, n, +b, o, fs}, r} ws s0:
      +fl = Cb.last.n(U32, List.reverse(&2, U32, fs), n)
      mp.go(f, me, List.append(&2, Mj, fld.jobs(fl, 0, b), MjArmFin{k, fl, b, o} <> r), ws, ms, s0)
    case 1n+f Con{MjFld{j, +m, b}, r} ws s0:
      mp.go(f, me, MjFldD{dom.get(ms.fs(ms), m), j, m, b} <> r, ws, ms, s0)
    case 1n+f Con{MjFldD{Cb.Dom{C.QN{}, k, A}, j, m, b}, r} ws s0:
      MrErr{me.refuse(me)}
    case 1n+f Con{MjFldD{Cb.Dom{q, k, +A}, j, m, b}, r} ws s0:
      mp.go(f, me, MjFldR{A, j, m, b} <> r, ws, ms, st.res(s0, A <> doms.all(ms.fs(ms), ms.nf(ms))))
    case 1n+f Con{MjFldR{A, +j, +m, +b}, r} ws St{h, Con{A2, rq}, cm}:
      +cs = free.of(A2, rmap(rq))
      mp.go(f, me, MjPiece{cs, A, fld.o(j, b), vnames(List.append(&2, U32, cs, [m]))} <> r, ws, ms, st.of(cm))
    case 1n+f Con{MjArmFin{k, +fl, b, o}, r} ws s0:
      mp.go(f, me, MjArmP{k, fl, b, o, pcs.pop(List.length(&2, U32, fl), ws, Nil{})} <> r, Nil{}, ms, s0)
    case 1n+f Con{MjArmP{+k, fl, +b, +o, PopP{ps, wr}}, r} ws s0:
      +head = "    case " ++ S.name.show(me.fl(me), k) ++ "{" ++ cat.sep(vnames(fl), ", ") ++ "}:\n      "
      mp.go(f, me, r, MvArm{head ++ seq(arm.ps(k, b, o, ps))} <> wr, ms, s0)

    case 1n+f Con{j, r} ws s0:
      MrErr{"bendbis: main_pure's walk is stuck"}

# The book
# --------

def td.T(t: W.Td) -> H.H:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      T
    case W.TdAdt{n, g, T, c, b}:
      T
    case W.TdNo{}:
      H.HTyp{H.HQua{C.QL{}, C.NoSp{}}, C.NoSp{}}

def td.retype(t: W.Td, T: H.H) -> W.Td:
  match t:
    case W.TdDef{n, x, T0, v, b, u, ffi, l, rs}:
      W.TdDef{n, x, T, v, b, u, ffi, l, rs}
    case o:
      o

# each show def gets its type (the source's Unit stands for it)
def retype(dl: List<&2, Dt>, +m: Map<&2, W.Td>) -> Map<&2, W.Td>:
  match dl:
    case Nil{}:
      m
    case Con{Dt{+k, T}, r}:
      retype(r, Map.set(&2, W.Td, m, k, td.retype(W.td.get(m, k), T)))

def pop.td(p: Map<&2, W.Td> & Maybe<&2, W.Td>) -> Map<&2, W.Td>:
  match p:
    case (m, x):
      m

def pop.tld(p: Map<&2, C.Tld> & Maybe<&2, C.Tld>) -> Map<&2, C.Tld>:
  match p:
    case (m, x):
      m

# main is pre + "main" now
def tl.main(+tl: Map<&2, W.Td>, +pre: String) -> Map<&2, W.Td>:
  Map.set(&2, W.Td, pop.td(Map.pop(&2, W.Td, tl, "main")), pre ++ "main", W.td.get(tl, "main"))

def bk.main(b: L.Bk, +pre: String) -> L.Bk:
  match b:
    case L.Bk{+tl, ct, btl, bct, bon, hols}:
      L.Bk{Map.set(&2, C.Tld, pop.tld(Map.pop(&2, C.Tld, tl, "main")), pre ++ "main", C.mp.get(C.Tld, C.TlNone{}, tl, "main")), ct, btl, bct, bon, hols}

# the checker's state with main renamed and the new entries shown as
# book_valid first shows them (bodies hidden)
def ks.main(k: K.Ks, +pre: String, th: Map<&2, W.Td>) -> K.Ks:
  match k:
    case K.Ks{tl, ct, tp, rs, g, fs, hols, el}:
      K.Ks{V.tl.into(th, tl.main(tl, pre)), ct, tp, rs, g, fs, hols, el}

def ks.ct(k: K.Ks) -> Map<&2, W.Cr>:
  match k:
    case K.Ks{tl, ct, tp, rs, g, fs, hols, el}:
      ct

def ks.hols(k: K.Ks) -> U32:
  match k:
    case K.Ks{tl, ct, tp, rs, g, fs, hols, el}:
      hols

# main_pure's answer: the book, or comp.ts's die
type Pr is Data:
  PrOk{tl: Map<&2, W.Td>, ct: Map<&2, W.Cr>, src: String}
  PrErr{m: String}

def er.msg(e: C.Er) -> String:
  match e:
    case C.Er{exp, obs, spn, txt, nte}:
      exp
    case C.ErRaw{msg}:
      msg

def pr.of(r: K.KR<Unit>, +fs: List<&2, K.Fi>, +src: String) -> Pr:
  match r:
    case K.KOk{v, K.Ks{tl, ct, tp, rs, g, f2, hols, el}}:
      PrOk{tl, ct, src}
    case K.KErr{e}:
      PrErr{"bendbis: main_pure's show defs fail their check: " ++ V.ek.show(fs, e)}

# the parsed show defs join the book, typed, and are checked after it
def pure.ds(ds: List<&2, C.Dcl>, +txt: List<&2, U32>, +dl: List<&2, Dt>, +pre: String, +ks: K.Ks, +bc: V.Bc, +src: String) -> Pr:
  +bb = V.bb.dcls(txt, False{}, ds, V.Bb{Map.new(&2, W.Td), Map.new(&2, W.Td), Map.new(&2, W.Cr), Nil{}, Nil{}})
  +evs = V.bb.evs(bb)
  pr.of(V.bv.go(evs, 0, V.last.go(evs, 0, Map.new(&2, U32)), retype(dl, V.bb.tl(bb)), bc)(ks.main(ks, pre, retype(dl, V.bb.th(bb)))), K.ks.fs(ks), src)

def pure.parsed(r: L.R<X.PV>, +txt: List<&2, U32>, +dl: List<&2, Dt>, +pre: String, +ks: K.Ks, +bc: V.Bc, +src: String) -> Pr:
  match r:
    case L.RErr{e}:
      PrErr{"bendbis: main_pure's show defs do not parse: " ++ er.msg(e)}
    case L.ROk{v, L.St{c, L.Env{t2, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}}}:
      pure.ds(List.reverse(&2, C.Dcl, ds), txt, dl, pre, ks, bc, src)

# the walk's answer: the source parsed (main_pure's parse_book) and checked
def pure.src(+src: String, +dl: List<&2, Dt>, +pre: String, lal: List<&2, L.Al>, +bk: L.Bk, +fid: U32, +ks: K.Ks, +bc: V.Bc) -> Pr:
  +txt = T.units(src)
  pure.parsed(Ps.parse.book(L.St{L.cur.of(txt), L.Env{txt, fid, "", lal, "", 0, Nil{}, 0, Nil{}, bk.main(bk, pre), Nil{}}}), txt, dl, pre, ks, bc, src)

def pure.fin(r: Mr, +pre: String, lal: List<&2, L.Al>, +bk: L.Bk, +fid: U32, +bc: V.Bc) -> Pr:
  match r:
    case MrErr{m}:
      PrErr{m}
    case MrOk{Con{MvPc{p}, wr}, +ms}:
      +src = cat.sep(List.append(&2, String, List.reverse(&2, String, ms.srcs(ms)), ["def main() -> IO(Unit):\n  " ++ seq([p, PcStr{"\n"}])]), "\n\n")
      pure.src(src, ms.dl(ms), pre, lal, bk, fid, ms.ks(ms), bc)
    case MrOk{wr, ms}:
      PrErr{"bendbis: main_pure's walk left no piece"}

# main_pure on a checked book whose main is not IO and is printable: tl and
# ct the checker's entries and constructors, ks its state, bk and fid the
# parser's tables and next file id, bc Base checked
def pure(+tl: Map<&2, W.Td>, +ct: Map<&2, W.Cr>, +ks: K.Ks, +bk: L.Bk, +fid: U32, +bc: V.Bc, frs: List<&2, Ld.Fr>) -> Pr:
  +w : W.W = W.W{tl, tl, False{}}
  +ks0 = keys.td(tl, keys.cr(ct, Nil{}))
  +pre = fresh(ks0, "main.show")
  +al = fresh(ks0, "_ns")
  +nss = nss.of(frs, nss.go(ks0, Nil{}))
  +me : Me = Me{w, pre, S.Fl{"", al2.go(nss, al, 0)}, all.b(w, td.T(W.td.get(tl, "IO.print")), Cb.DUMMY()), td.T(W.td.get(tl, "Array.to_list")), td.T(W.td.get(tl, "main"))}
  pure.fin(mp.go(4294967295n, me, [MjPiece{Nil{}, td.T(W.td.get(tl, "main")), "", [pre ++ "main()"]}], Nil{}, Ms{Map.new(&2, Cb.Dom), 0, Map.new(&2, String), 0, Nil{}, Nil{}, ks}, st.of(W.cm.new())), pre, all.go(nss, al, 0), bk, fid, bc)

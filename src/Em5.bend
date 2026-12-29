import Base
import ./Text.bend as T
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Cb.bend as Cb
import ./Ca.bend as Ca
import ./Em1.bend as E
import ./Em4.bend as U
import ./RuntimeC.bend as R
import ./Pool.bend as P
import ./Leaf.bend as Lf

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Em5: the C file (comp.ts L2650-2667 c_ids, L2727-2782 c_header,
# L2784-2827 compile_book): the units' live segments, the header's ids and
# tables, the spins, the effects' sources and the runtime, its CID(k) and
# FID(k) named.

# Text helpers
# ------------

def str.rep.go(s: String, +r: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{+c}, t}:
      Bool.pick(String, U32.is_eq(c, 35), r, SCon{Chr{c}, SNil{}}) ++ str.rep.go(t, r)

# f.replaceAll("#", r)
def str.rep(s: String, +r: String) -> String:
  str.rep.go(s, r)

def reg.go(k: Nat, +f: String, +i: Nat) -> List<&2, String>:
  match k:
    case 0n:
      Nil{}
    case 1n+r:
      str.rep(f, Nat.show(i)) <> reg.go(r, f, Nat.add(i, 1n))

# [...Array(k).keys()].map((i) => f.replaceAll("#", String(i))).join(" ")
def reg(+f: String, +k: Nat) -> String:
  String.join(reg.go(k, f, 0n), " ")

def b2n(b: Bool) -> String:
  Bool.pick(String, b, "1", "0")

def nat.max(+a: Nat, +b: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(a, b), b, a)

# c_ids
# -----

type SsEs is Data:
  SsEs{ss: List<&2, String>, es: Ca.Es}

def sses.ss(+r: SsEs) -> List<&2, String>:
  match r:
    case SsEs{ss, es}:
      ss

def sses.es(+r: SsEs) -> Ca.Es:
  match r:
    case SsEs{ss, es}:
      es

def cid.ok(+es: Ca.Es, +p: String, +q: String) -> Bool:
  Bool.or(Cb.bk.names(Ca.es.bk(es), q), Ca.es.id.known(es, p ++ "_" ++ q))

# [m === "" ? k : m + ":" + k, k].find((q) => q in ctrs || q in tlds ||
# FL.ids.has(p + "_" + q))
def cid.q(+es: Ca.Es, +p: String, +m: String, +k: String) -> Maybe<&2, String>:
  +a = Bool.pick(String, String.is_empty(m), k, m ++ ":" ++ k)
  Bool.pick(Maybe<&2, String>, cid.ok(es, p, a), Some{a}, Bool.pick(Maybe<&2, String>, cid.ok(es, p, k), Some{k}, None{}))

def cid.name(m: Maybe<&2, String>, +p: String, +k: String, +es: Ca.Es) -> Ca.SEs:
  match m:
    case Some{+q}:
      Ca.name.id(p ++ "_", q, es)
    case None{}:
      Ca.SEs{"", Ca.es.die(es, p ++ "(" ++ k ++ ") names no constructor or def")}

def cids.go(toks: List<&2, Cb.Ct>, +m: String, +es: Ca.Es, acc: List<&2, String>) -> SsEs:
  match toks:
    case Nil{}:
      SsEs{List.reverse(&2, String, acc), es}
    case Con{Cb.CtRaw{bs}, r}:
      cids.go(r, m, es, T.str(T.of_bytes(bs)) <> acc)
    case Con{Cb.CtId{cid, +k}, r}:
      +p = Bool.pick(String, cid, "CID", "FID")
      +nr = cid.name(cid.q(es, p, m, k), p, k, es)
      cids.go(r, m, Ca.ses.es(nr), Ca.ses.s(nr) <> acc)

# c_ids(src, m): each CID(k) and FID(k) its name_id
def c.ids(src: List<&2, U32>, +m: String, +es: Ca.Es) -> Ca.SEs:
  +r = cids.go(Cb.c.toks(src), m, es, Nil{})
  Ca.SEs{String.concat(sses.ss(r)), sses.es(r)}

# c_header
# --------

# a constructor's or foreign def's id: its node's size (a size class past
# WIDE) and its boxed field's depth from the end
type Cid is Data:
  Cid{k: String, n: U32, d: U32}

# floor(log2(n)): Math.log2 of a size class, a power of two
def log2.go(fuel: Nat, +n: U32, +acc: U32) -> U32:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      Bool.pick(U32, U32.is_le(n, 1), acc, log2.go(f, U32.div(n, 2), (acc + 1 : U32)))

def cid.n(+n: U32) -> U32:
  Bool.pick(U32, U32.is_gt(n, Cb.WIDE()), (240 + log2.go(32n, n, 0) : U32), n)

# cids.set(k, ...): a key set again keeps its place
def cid.put(cs: List<&2, Cid>, +k: String, +n: U32, +d: U32) -> List<&2, Cid>:
  match cs:
    case Nil{}:
      [Cid{k, cid.n(n), d}]
    case Con{Cid{+k0, +n0, +d0}, +r}:
      Bool.pick(List<&2, Cid>, String.eq(k0, k), Cid{k, cid.n(n), d} <> r, Cid{k0, n0, d0} <> cid.put(r, k, n, d))

def last.box.go(ks: List<&2, Cb.Ki>, +i: U32, +at: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match ks:
    case Nil{}:
      at
    case Con{kd, r}:
      last.box.go(r, (i + 1 : U32), Bool.pick(Maybe<&2, U32>, Cb.ki.eq(kd, Cb.KB{}), Some{i}, at))

type CsEs is Data:
  CsEs{cs: List<&2, Cid>, es: Ca.Es}

def cses.cs(+r: CsEs) -> List<&2, Cid>:
  match r:
    case CsEs{cs, es}:
      cs

def cses.es(+r: CsEs) -> Ca.Es:
  match r:
    case CsEs{cs, es}:
      es

def ctr.d(m: Maybe<&2, U32>, +n: U32) -> U32:
  match m:
    case None{}:
      0
    case Some{+at}:
      ((n - 1 : U32) - at : U32)

# each constructor c of an ADT k: lay_node(c.k), and lay_holds over its
# telescope's return
def cids.ctrs(crs: List<&2, W.Cr>, +k: String, +es: Ca.Es, +cs: List<&2, Cid>) -> CsEs:
  match crs:
    case Nil{}:
      CsEs{cs, es}
    case Con{W.Cr{+ck, cn, +cT, cf}, r}:
      +nr = Ca.es.node(es, ck)
      +lay = Ca.layes.l(nr)
      +n = U32.from_nat(List.length(&2, Cb.Ki, Cb.lay.ks(lay)))
      +ret = Cb.tu.ret(Cb.tele.unbind(Cb.bk.w(Ca.es.bk(es)), cT))
      +hr = Ca.es.lay.holds(Ca.layes.es(nr), ret, lay, k)
      +d = ctr.d(last.box.go(Cb.lay.ks(Ca.layes.l(hr)), 0, None{}), n)
      cids.ctrs(r, k, Ca.layes.es(hr), cid.put(cs, ck, n, d))

def td.ctrs(t: W.Td) -> List<&2, W.Cr>:
  match t:
    case W.TdAdt{n, g, T, c, b}:
      c
    case _:
      Nil{}

def cids.srcs(ks: List<&2, String>, +es: Ca.Es, +cs: List<&2, Cid>) -> CsEs:
  match ks:
    case Nil{}:
      CsEs{cs, es}
    case Con{+k, r}:
      +cr = cids.ctrs(td.ctrs(Cb.bk.td(Ca.es.bk(es), k)), k, es, cs)
      cids.srcs(r, cses.es(cr), cses.cs(cr))

def cids.ffi(ks: List<&2, String>, +es: Ca.Es, +cs: List<&2, Cid>) -> CsEs:
  match ks:
    case Nil{}:
      CsEs{cs, es}
    case Con{+k, r}:
      +fr = Ca.es.fun(es, k)
      +n = U32.from_nat(List.length(&2, Cb.Lay, Cb.fn.lays.of(Ca.fnes.f(fr))))
      cids.ffi(r, Ca.fnes.es(fr), cid.put(cs, k, n, 0))

# the segments with a fork (lf: Leaf.bend's names; a leaf's fork is not
# one)
def segs.forky(segs: List<&2, E.Seg>, +lf: List<&2, String>) -> List<&2, String>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, r}:
      +tl = segs.forky(r, lf)
      Bool.pick(List<&2, String>, Bool.and(E.seg.fork(s), Bool.not(Lf.among(E.seg.def(s), lf))), E.seg.fid.of(s) <> tl, tl)

def refs.edges(rs: List<&2, String>, +to: String) -> List<&2, Ca.Edge>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r, t}:
      Ca.Edge{r, to} <> refs.edges(t, to)

# [r, s.fid] for each segment s and each r it refers to (none for a
# leaf's segment: what it reaches makes it no forking one)
def segs.in.edges(segs: List<&2, E.Seg>, +lf: List<&2, String>) -> List<&2, Ca.Edge>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, r}:
      +tl = segs.in.edges(r, lf)
      Bool.pick(List<&2, Ca.Edge>, Lf.among(E.seg.def(s), lf), tl, List.append(&2, Ca.Edge, refs.edges(E.seg.refs(s), E.seg.fid.of(s)), tl))

# a segment is of the def named n
def leaf.hit(+n: String, segs: List<&2, E.Seg>) -> Bool:
  match segs:
    case Nil{}:
      False{}
    case Con{+s, r}:
      Bool.or(Lf.one(E.seg.def(s), n), leaf.hit(n, r))

# some key of the book's is the def named n
def leaf.known(+n: String, ks: List<&2, String>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{+k, r}:
      Bool.or(Lf.one(k, n), leaf.known(n, r))

# the first name that is no def's: neither one with a segment here nor one
# of the book's (a def this program does not reach is still a def: a
# name fails the build only when it names nothing, DESIGN.md's leaves)
def leaf.miss(ns: List<&2, String>, +segs: List<&2, E.Seg>, +ks: List<&2, String>) -> Maybe<&2, String>:
  match ns:
    case Nil{}:
      None{}
    case Con{+n, r}:
      Bool.pick(Maybe<&2, String>, Bool.or(leaf.hit(n, segs), leaf.known(n, ks)), leaf.miss(r, segs, ks), Some{n})

def leaf.die(m: Maybe<&2, String>, es: Ca.Es) -> Ca.Es:
  match m:
    case None{}:
      es
    case Some{n}:
      Ca.es.die(es, "bendbis leaf: BENDBIS_LEAF names no def: " ++ n)

# s.frame === null ? 0 : s.params.length - s.frame.at.length
def fr.n(m: Maybe<&2, E.Frame>, +np: Nat) -> Nat:
  match m:
    case None{}:
      0n
    case Some{E.Frame{pop, at}}:
      Nat.sub(np, List.length(&2, U32, at))

def fid.rows(segs: List<&2, E.Seg>, +bangs: Cb.Os, +forky: Map<&2, Bool>) -> List<&2, String>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, r}:
      +np = List.length(&2, String, E.seg.params(s))
      +fr = fr.n(E.seg.frame(s), np)
      +row = "{ " ++ Nat.show(np) ++ ", " ++ Nat.show(fr) ++ ", " ++ b2n(Cb.os.has(bangs, E.seg.def(s))) ++ ", " ++ b2n(Bool.not(C.mp.has(Bool, forky, E.seg.fid.of(s)))) ++ " }"
      row <> fid.rows(r, bangs, forky)

def frame.at.n(f: E.Frame) -> Nat:
  match f:
    case E.Frame{pop, at}:
      List.length(&2, U32, at)

def cid.rows(cs: List<&2, Cid>, +es: Ca.Es) -> List<&2, String>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Cid{+k, +n, +d}, r}:
      ("{ " ++ U32.show(n) ++ ", " ++ b2n(Ca.fact(es, "ctr", k)) ++ ", " ++ U32.show(d) ++ " }") <> cid.rows(r, es)

def defines(xs: List<&2, String>, +i: U32) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      ("#define " ++ x ++ " " ++ U32.show(i)) <> defines(r, (i + 1 : U32))

def cid.macs(cs: List<&2, Cid>, +es: Ca.Es, acc: List<&2, String>) -> SsEs:
  match cs:
    case Nil{}:
      SsEs{List.reverse(&2, String, acc), es}
    case Con{Cid{+k, n, d}, r}:
      +mr = Ca.cid.mac(k, es)
      cid.macs(r, Ca.ses.es(mr), Ca.ses.s(mr) <> acc)

def seg.fids(segs: List<&2, E.Seg>) -> List<&2, String>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, r}:
      E.seg.fid.of(s) <> seg.fids(r)

def ret.ws.max(segs: List<&2, E.Seg>, +m: Nat) -> Nat:
  match segs:
    case Nil{}:
      m
    case Con{+s, r}:
      ret.ws.max(r, nat.max(m, List.length(&2, Cb.Ki, Cb.lay.ks(E.seg.ret(s)))))

def params.max(segs: List<&2, E.Seg>, +m: Nat) -> Nat:
  match segs:
    case Nil{}:
      m
    case Con{+s, r}:
      +top = Maybe.is_none(&2, E.Frame, E.seg.frame(s))
      params.max(r, Bool.pick(Nat, top, nat.max(m, List.length(&2, String, E.seg.params(s))), m))

def params.wide(segs: List<&2, E.Seg>) -> Bool:
  match segs:
    case Nil{}:
      False{}
    case Con{+s, r}:
      Bool.or(U32.is_gt(U32.from_nat(List.length(&2, String, E.seg.params(s))), Cb.WIDE()), params.wide(r))

def cids.wide(cs: List<&2, Cid>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{Cid{k, +n, d}, r}:
      Bool.or(U32.is_gt(n, 255), cids.wide(r))

def ws.rp(+ws: List<&2, String>, +n: Nat) -> List<&2, String>:
  Bool.pick(List<&2, String>, Nat.is_gt(n, 6n), List.append(&2, String, List.take(&2, String, ws, 6n), "rp" <> List.drop(&2, String, ws, 6n)), ws)

def tab.rows(rs: List<&2, String>, +i: U32) -> List<&2, String>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r, t}:
      ("CONSTV u64 TAB_" ++ U32.show(i) ++ "[] = { " ++ r ++ " };") <> tab.rows(t, (i + 1 : U32))

def wl.x(fids: List<&2, String>) -> List<&2, String>:
  match fids:
    case Nil{}:
      Nil{}
    case Con{f, r}:
      ("WL_X(" ++ f ++ ")") <> wl.x(r)

def ids.over(+n: Nat) -> Bool:
  Nat.is_gt(n, 65536n)

# c_header(segs, clos)
def c.header(+segs: List<&2, E.Seg>, +clos: List<&2, String>, +ms: E.EmSt) -> E.SM:
  +arg = E.val.new([""], Cb.W64(), Nil{}, False{})
  +s1 = E.seg.new(0, "IO~emit", Cb.BOX(), [arg], None{}, ms)
  +s2 = E.seg.new(0, "Clo~apply", Cb.BOX(), [arg, arg], None{}, E.segm.ms(s1))
  +entries = List.append(&2, E.Seg, segs, [E.segm.seg(s1), E.segm.seg(s2)])
  +es0 = E.emst.es(E.segm.ms(s2))
  +srcs = Ca.es.srcs(es0)
  +c1 = cids.srcs(srcs, es0, Nil{})
  +c2 = cids.ffi(U.done.of(srcs, Ca.es.bk(es0), True{}), cses.es(c1), cses.cs(c1))
  +cs = cses.cs(c2)
  +fr = Ca.seg.fid("Clo~apply", cses.es(c2))
  +es1 = Ca.ses.es(fr)
  +lf = Lf.names(Cb.bk.ef(Ca.es.bk(es0), Lf.KEY()))
  +forky = Ca.graph.close(segs.forky(segs, lf), List.append(&2, Ca.Edge, segs.in.edges(segs, lf), refs.edges(clos, Ca.ses.s(fr))))
  +bad = Bool.or(params.wide(entries), cids.wide(cs))
  +mr = cid.macs(cs, es1, Nil{})
  +macs = sses.ss(mr)
  +fids = List.append(&2, String, seg.fids(entries), ["FID_EXIT", "FID_ENTER"])
  +over = Bool.or(ids.over(List.length(&2, String, macs)), ids.over(List.length(&2, String, fids)))
  +es2 = sses.es(mr)
  +resw = ret.ws.max(entries, 0n)
  +n = params.max(entries, resw)
  +ws = ws.rp(String.split(reg("r#", n), Chr{32}), n)
  +mf = Ca.seg.fid("main", es2)
  +es3 = Ca.ses.es(mf)
  +defs = List.concat(&2, String, [defines(macs, 0), defines(fids, 0), [
    "CONSTV Fid FID_T[] = { " ++ String.join(fid.rows(entries, Ca.es.bangs(es3), forky), ", ") ++ " };",
    "CONSTV Cid CID_T[] = { " ++ String.join(cid.rows(cs, es3), ", ") ++ " };",
    "#define STAT_LEN " ++ Nat.show(List.length(&2, String, Ca.es.img(es3))),
    "#define WL_RESW " ++ Nat.show(resw),
    "#define BANGS " ++ Nat.show(List.length(&2, String, Cb.os.list(Ca.es.bangs(es3)))),
    "#define WL_BANK Term " ++ String.join(ws, ", ") ++ ";",
    "#define WL_LOAD(A, N) do { " ++ reg("if ((N) <= #) break; r# = e.mem[(A) + #];", n) ++ " } while (0);",
    "#define WL_LAST(X) switch (war) { " ++ reg("case #: r# = (X); break;", n) ++ " }",
    "#define WL_SAVE(V) " ++ reg("(V)[#] = r#;", resw),
    "#define WL_TAKE(V) " ++ reg("r# = (V)[#];", resw),
    "#define WL_SIG Env e, DEV Term* sp, u32 seq, u32 rn, Term " ++ String.join(ws, ", Term "),
    "#define WL_ALL e, sp, seq, rn, " ++ String.join(ws, ", "),
    "#define WL_TABLE " ++ String.join(wl.x(seg.fids(entries)), " ") ++ " WL_X(FID_EXIT)",
    "#define MAIN_FID " ++ Ca.ses.s(mf),
    "#define BLK_SHR " ++ b2n(Ca.fact(es3, "type", "Array"))]])
  +text = String.join(String.join(defs, "\n") <> tab.rows(Ca.es.tabs(es3), 0), "\n\n")
  +es4 = Bool.pick(Ca.Es, bad, Ca.es.die(es3, "an arity over " ++ U32.show(Cb.WIDE())), Bool.pick(Ca.Es, over, Ca.es.die(es3, "an id over 65535"), es3))
  E.SM{text, E.emst.set.es(E.segm.ms(s2), leaf.die(leaf.miss(lf, segs, Map.keys(&2, W.Td, Cb.bk.real(Ca.es.bk(es0)))), es4))}

# compile_book
# ------------

def us.segs(us: List<&2, E.UnitOut>) -> List<&2, E.Seg>:
  match us:
    case Nil{}:
      Nil{}
    case Con{+u, r}:
      List.append(&2, E.Seg, E.uout.segs(u), us.segs(r))

def us.clos(us: List<&2, E.UnitOut>) -> List<&2, String>:
  match us:
    case Nil{}:
      Nil{}
    case Con{+u, r}:
      List.append(&2, String, Cb.os.list(E.uout.clos(u)), us.clos(r))

def refs.out(rs: List<&2, String>, +from: String) -> List<&2, Ca.Edge>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r, t}:
      Ca.Edge{from, r} <> refs.out(t, from)

# [s.fid, r] for each segment s and each r it refers to
def segs.out.edges(segs: List<&2, E.Seg>) -> List<&2, Ca.Edge>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, r}:
      List.append(&2, Ca.Edge, refs.out(E.seg.refs(s), E.seg.fid.of(s)), segs.out.edges(r))

def fids.of(ks: List<&2, String>, +es: Ca.Es, acc: List<&2, String>) -> SsEs:
  match ks:
    case Nil{}:
      SsEs{List.reverse(&2, String, acc), es}
    case Con{+k, r}:
      +fr = Ca.seg.fid(k, es)
      fids.of(r, Ca.ses.es(fr), Ca.ses.s(fr) <> acc)

def doms.wide(ds: List<&2, Cb.Dom>, +bk: Cb.Bk) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{+d, r}:
      Bool.or(Cb.ty.holds(bk, Cb.dom.A(d), Cb.HpTag{["ADT", "Typ", "Qua", "Min", "Eql"], True{}}), doms.wide(r, bk))

type BEs2 is Data:
  BEs2{z: Bool, es: Ca.Es}

def bes2.z(+r: BEs2) -> Bool:
  match r:
    case BEs2{z, es}:
      z

def bes2.es(+r: BEs2) -> Ca.Es:
  match r:
    case BEs2{z, es}:
      es

# [...FL.bangs].some((k) => fun_of(k).live.some(([, , A]) => ty_holds(A,
# { tags: "ADT Typ Qua Min Eql", not: true })))
def bangs.wide(ks: List<&2, String>, found: Bool, +es: Ca.Es) -> BEs2:
  match ks found:
    case _ True{}:
      BEs2{True{}, es}
    case Nil{} False{}:
      BEs2{False{}, es}
    case Con{+k, r} False{}:
      +fr = Ca.es.fun(es, k)
      +es2 = Ca.fnes.es(fr)
      bangs.wide(r, doms.wide(Cb.fn.live(Ca.fnes.f(fr)), Ca.es.bk(es2)), es2)

def segs.live(segs: List<&2, E.Seg>, +native: Bool, +live: Map<&2, Bool>) -> List<&2, E.Seg>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, r}:
      +tl = segs.live(r, native, live)
      +hit = Bool.and(Bool.not(Bool.xor(E.seg.native(s), native)), C.mp.has(Bool, live, E.seg.fid.of(s)))
      Bool.pick(List<&2, E.Seg>, hit, s <> tl, tl)

def spin.heads(segs: List<&2, E.Seg>) -> List<&2, String>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, r}:
      (E.seg.head(s) ++ ";") <> spin.heads(r)

def spin.texts(segs: List<&2, E.Seg>) -> List<&2, String>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, r}:
      String.join(E.seg.lines(s), "\n") <> spin.texts(r)

def seg.case(+s: E.Seg, +dev: Map<&2, Bool>) -> String:
  +ls = E.seg.lines(s)
  +body = Bool.pick(List<&2, String>, E.seg.spin(s), List.append(&2, String, "WL_SPIN" <> ls, ["WL_SPUN"]), ls)
  +out = List.append(&2, String, ("  WL_CASE(" ++ E.seg.fid.of(s) ++ ")") <> E.seg.text(List.append(&2, String, E.seg.take(s), "WL_OPEN" <> body), 2), ["  }}"])
  String.join(Bool.pick(List<&2, String>, C.mp.has(Bool, dev, E.seg.fid.of(s)), out, List.append(&2, String, "#if !DEVICE" <> out, ["#endif"])), "\n")

def seg.cases(segs: List<&2, E.Seg>, +dev: Map<&2, Bool>) -> List<&2, String>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, r}:
      seg.case(s, dev) <> seg.cases(r, dev)

def effs.reqs(xs: List<&2, Cb.Ex>, +es: Ca.Es, acc: List<&2, String>) -> SsEs:
  match xs:
    case Nil{}:
      SsEs{List.reverse(&2, String, acc), es}
    case Con{+x, r}:
      +cr = c.ids(Cb.ex.src(x), Cb.ex.m(x), es)
      effs.reqs(r, Ca.ses.es(cr), Ca.ses.s(cr) <> acc)

def str.split0(s: String) -> List<&2, String>:
  String.split(s, Chr{0})

def holes(rs: List<&2, String>, +fs: List<&2, String>) -> String:
  match rs fs:
    case Con{r, rr} Con{f, fr}:
      r ++ f ++ holes(rr, fr)
    case Con{r, rr} Nil{}:
      String.concat(r <> rr)
    case Nil{} _:
      ""

type Out is Data:
  OutOk{c: String}
  OutErr{m: String}

def out.of(m: Maybe<&2, String>, +c: String) -> Out:
  match m:
    case Some{e}:
      OutErr{e}
    case None{}:
      OutOk{c}

# what bendbis adds after the header, in the runtime's first hole (past
# its includes): Native.bend's huge pages shim, when the natives are on
def head.more(n: Maybe<&2, Cb.Ef>) -> String:
  match n:
    case None{}:
      ""
    case Some{Cb.Ef{p, m, s}}:
      m

# the runtime's text: upstream's, and with the natives on Pool.bend's
# edits made in it (None: a line an edit names is not in the text)
def rt.text(n: Maybe<&2, Cb.Ef>) -> Maybe<&2, String>:
  match n:
    case None{}:
      Some{R.RUNTIME_C()}
    case Some{e}:
      P.patch(R.RUNTIME_C())

def rt.or(m: Maybe<&2, String>) -> String:
  match m:
    case Some{s}:
      s
    case None{}:
      R.RUNTIME_C()

def rt.die(m: Maybe<&2, String>, es: Ca.Es) -> Ca.Es:
  match m:
    case Some{s}:
      es
    case None{}:
      Ca.es.die(es, "bendbis pool: the runtime's text is not the one src/Pool.bend's edits name")

# compile_book(book), past file_book: c_units, the live segments, the
# header, the spins, the cases, the effects and the runtime
def compile(+bk: Cb.Bk, +fl: Cb.Fl) -> Out:
  +cu = U.c.units(E.emst.new(Ca.es.new(bk, fl)))
  +ms = U.cur.ms(cu)
  +us = U.cur.us(cu)
  +all = us.segs(us)
  +clos = us.clos(us)
  +edges = segs.out.edges(all)
  +es0 = E.emst.es(ms)
  +lr = fids.of("main" <> Ca.es.fids(es0), es0, Nil{})
  +live = Ca.graph.close(sses.ss(lr), edges)
  +bangs = Cb.os.list(Ca.es.bangs(sses.es(lr)))
  +wr = bangs.wide(bangs, False{}, sses.es(lr))
  +dr = fids.of(bangs, bes2.es(wr), Nil{})
  +dev = Ca.graph.close(List.append(&2, String, sses.ss(dr), Bool.pick(List<&2, String>, bes2.z(wr), clos, Nil{})), edges)
  +segs = segs.live(all, False{}, live)
  +spins = segs.live(all, True{}, live)
  +hr = c.header(segs, clos, E.emst.set.es(ms, sses.es(dr)))
  +es1 = E.emst.es(E.sm.ms(hr))
  +imgs = String.join(Ca.es.img(es1), ", ")
  +img = String.join(List.append(&2, String, ["CONSTV u64 STAT_IMG[] = { " ++ Bool.pick(String, String.is_empty(imgs), "0", imgs) ++ " };", String.join(spin.heads(spins), "\n")], spin.texts(spins)), "\n\n")
  +text = String.join(seg.cases(segs, dev), "\n\n")
  +rq = effs.reqs(Ca.es.effs(es1), es1, Nil{})
  +rtx = rt.text(Cb.bk.ef(bk, "bendbis thp"))
  +rr = c.ids(T.cps.of(rt.or(rtx)), "", sses.es(rq))
  +es2 = rt.die(rtx, Ca.ses.es(rr))
  out.of(Ca.es.err(es2), holes(str.split0(Ca.ses.s(rr)), [E.sm.s(hr) ++ head.more(Cb.bk.ef(bk, "bendbis thp")), img, text, String.concat(sses.ss(rq))]))

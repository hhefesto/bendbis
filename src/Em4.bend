import Base
import ./Text.bend as T
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Cb.bend as Cb
import ./Ca.bend as Ca
import ./Em1.bend as E
import ./Em2.bend as F
import ./Em3.bend as G

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Em4: the C emitter's units (comp.ts L1700-1713 unit_new/unit_emit,
# L2088-2117 emit_open/emit_native's unit, L2699-2725 c_units): each done
# def's unit and each spin's, emitted by Em3's machine, again and again
# until no pass adds a fact. A unit's segments are its parked ones, by
# slot (Em2); a spin's segment is placed last, as comp.ts pushes it after
# its body.

# Seg's slot
def seg.set.slot(s: E.Seg, +n: U32) -> E.Seg:
  match s:
    case E.Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      E.Seg{n, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}

# no slot yet: a spin's, until its body is done
def NO_SLOT() -> U32:
  4294967295

# a top-level's type
def td.T(t: W.Td) -> H.H:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      T
    case W.TdAdt{n, g, T, c, b}:
      T
    case W.TdNo{}:
      H.HTyp{H.HQua{C.QL{}, C.NoSp{}}, C.NoSp{}}

# emit_open
# ---------

type Op is Data:
  Op{sc: E.Sc, vals: List<&2, E.Val>, h: H.H, ms: E.EmSt}

def op.sc(+r: Op) -> E.Sc:
  match r:
    case Op{sc, vals, h, ms}:
      sc

def op.vals(+r: Op) -> List<&2, E.Val>:
  match r:
    case Op{sc, vals, h, ms}:
      vals

def op.h(+r: Op) -> H.H:
  match r:
    case Op{sc, vals, h, ms}:
      h

def op.ms(+r: Op) -> E.EmSt:
  match r:
    case Op{sc, vals, h, ms}:
      ms

def dom.name(m: Maybe<&2, Cb.Dom>) -> String:
  match m:
    case Some{d}:
      Cb.dom.k(d)
    case None{}:
      "k"

def open.names(ks: List<&2, Cb.Ki>, +k: String, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, String>) -> E.LsSc:
  match ks:
    case Nil{}:
      E.LsSc{List.reverse(&2, String, acc), sc, ms}
    case Con{x, r}:
      +nr = E.name.local(sc, ms, k)
      open.names(r, k, E.ssc.sc(nr), E.ssc.ms(nr), E.ssc.s(nr) <> acc)

def open.rs(ks: List<&2, Cb.Ki>, +r: Maybe<&2, String>) -> List<&2, Maybe<&2, String>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      r <> open.rs(t, r)

def open.key(b: Bool, +key: String) -> Maybe<&2, String>:
  match b:
    case True{}:
      Some{key}
    case False{}:
      None{}

# lays.map((l, i) => val_new(l.ks.map(() => name_local(sc, live[i]?.[1]
# ?? "k")), l, l.ks.map(() => brw[i] ? arg_key(k, i) : null)))
def open.vals(lays: List<&2, Cb.Lay>, +live: List<&2, Cb.Dom>, +brw: List<&2, Bool>, +k: String, +i: U32, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, E.Val>) -> E.VsSc:
  match lays:
    case Nil{}:
      E.VsSc{List.reverse(&2, E.Val, acc), sc, ms}
    case Con{+l, r}:
      +nr = open.names(Cb.lay.ks(l), dom.name(Ca.dom.at(live, U32.to_nat(i))), sc, ms, Nil{})
      +rs = open.rs(Cb.lay.ks(l), open.key(Ca.list.nth(Bool, brw, U32.to_nat(i), False{}), Ca.arg.key(k, i)))
      +v = E.val.new(E.lssc.ss(nr), l, rs, False{})
      open.vals(r, live, brw, k, (i + 1 : U32), E.lssc.sc(nr), E.lssc.ms(nr), v <> acc)

# emit_open(k): a new scope (fresh names, fold fuel), the def's segment
# (slot: its own, or NO_SLOT for a spin), its parameters' values
def slot.of(own: Bool, +ms: E.EmSt) -> E.UM:
  match own:
    case True{}:
      E.emst.alloc.slot(ms)
    case False{}:
      E.UM{NO_SLOT(), ms}
def emit.open(+k: String, +slot: Bool, +ms: E.EmSt) -> Op:
  +ms0 = E.emst.scope.reset(ms)
  +fr = Ca.es.fun(E.emst.es(ms0), k)
  +f = Ca.fnes.f(fr)
  +br = Ca.brw.of(Ca.fnes.es(fr), k)
  +ms1 = E.emst.set.es(ms0, Ca.bses.es(br))
  +s0 = E.seg.new(NO_SLOT(), "", Cb.BOX(), Nil{}, None{}, ms1)
  +sc0 : E.Sc = E.Sc{E.segm.seg(s0), Nil{}, Nil{}, Nil{}, ""}
  +vr = open.vals(Cb.fn.lays.of(f), Cb.fn.live(f), Ca.bses.zs(br), k, 0, sc0, E.segm.ms(s0), Nil{})
  +vals = E.vssc.vs(vr)
  +sl = slot.of(slot, E.vssc.ms(vr))
  +sr = E.seg.new(E.um.u(sl), k, Cb.fn.ret(f), vals, None{}, E.um.ms(sl))
  +sc : E.Sc = E.Sc{E.segm.seg(sr), Nil{}, Nil{}, Nil{}, k}
  Op{sc, vals, Cb.fn.h(f), E.segm.ms(sr)}

# a body run by the machine; its last segment parked
def run.fin(m: G.M) -> E.EmSt:
  match m:
    case G.M{js, vs, sc, ms}:
      F.sc.park(sc, ms)
def run.body(+h: H.H, +T: H.H, +vals: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, +sc: E.Sc, +ms: E.EmSt) -> E.EmSt:
  +m = G.em.go(4294967295n, G.M{[G.BGo{h, Some{T}, vals, dst}], Nil{}, sc, ms})
  run.fin(m)

# a def's unit: emit_open, then (foreign) its constructor put, else its
# body
def unit.def.at(ffi: Bool, +k: String, +o: Op) -> E.EmSt:
  match ffi:
    case True{}:
      +sc = op.sc(o)
      +cr = E.ctr.build(sc, op.ms(o), k, E.seg.params(E.sc.seg(sc)), False{})
      +pr = F.emit.put(E.ssc.sc(cr), E.ssc.ms(cr), None{}, E.val.new([E.ssc.s(cr)], Cb.BOX(), Nil{}, False{}))
      F.sc.park(E.scm.sc(pr), E.scm.ms(pr))
    case False{}:
      +T = td.T(Cb.bk.td(Ca.es.bk(E.emst.es(op.ms(o))), k))
      run.body(op.h(o), T, op.vals(o), None{}, op.sc(o), op.ms(o))

def unit.def(ffi: Bool, +k: String, +ms: E.EmSt) -> E.EmSt:
  unit.def.at(ffi, k, emit.open(k, True{}, E.emst.unit.start(ms, k)))

# a spin's text
# ------------

def o.ws(ks: List<&2, Cb.Ki>, +j: U32) -> List<&2, String>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      ("o[" ++ U32.show(j) ++ "]") <> o.ws(r, (j + 1 : U32))

def spin.hs(ks: List<&2, Cb.Ki>, +i: U32, +es: Ca.Es) -> List<&2, String>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+kd, r}:
      +tl = spin.hs(r, (i + 1 : U32), es)
      Bool.pick(List<&2, String>, E.arr.q(kd, es), ("Term h" ++ U32.show(i) ++ " = r" ++ U32.show(i) ++ ";") <> tl, tl)

def spin.params(ks: List<&2, Cb.Ki>, +i: U32, +es: Ca.Es) -> String:
  match ks:
    case Nil{}:
      ""
    case Con{+kd, r}:
      +q = Bool.pick(String, E.arr.q(kd, es), ", u64 q" ++ U32.show(i), "")
      ", " ++ E.lay.c(kd) ++ " r" ++ U32.show(i) ++ q ++ spin.params(r, (i + 1 : U32), es)

# a JS string's length: UTF-16 units
def u16.len(s: String, +n: Nat) -> Nat:
  match s:
    case SNil{}:
      n
    case SCon{Chr{+c}, t}:
      u16.len(t, Nat.add(n, Bool.pick(Nat, U32.is_gt(c, 65535), 2n, 1n)))

def is.word.ch(c: Char) -> Bool:
  match c:
    case Chr{+x}:
      Bool.or(Bool.or(Bool.and(U32.is_ge(x, 48), U32.is_le(x, 57)), U32.is_eq(x, 95)), Bool.or(Bool.and(U32.is_ge(x, 65), U32.is_le(x, 90)), Bool.and(U32.is_ge(x, 97), U32.is_le(x, 122))))

def f32.at(+s: String) -> Bool:
  Bool.or(String.starts_with(s, "f32_unbox("), String.starts_with(s, "f32_rewrap("))

# /\bf32_(?:unbox|rewrap)\(/.test(text)
def f32.go(s: String, +wb: Bool) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{+c, +t}:
      Bool.or(Bool.and(wb, f32.at(SCon{c, t})), f32.go(t, Bool.not(is.word.ch(c))))

def SPIN_FAR() -> Nat:
  8192n

# a native's body (src/Native.bend) in place of the def's, where one is
# known for the def and the spin's parameters are the ones it is for
def nat.body(n: Maybe<&2, Cb.Ef>, +ps: String, body: List<&2, String>) -> List<&2, String>:
  match n:
    case None{}:
      body
    case Some{Cb.Ef{p, m, s}}:
      Bool.pick(List<&2, String>, String.eq(p, ps), String.split(m, Chr{10}), body)

def nat.fits(n: Maybe<&2, Cb.Ef>, +ps: String) -> Bool:
  match n:
    case None{}:
      False{}
    case Some{Cb.Ef{p, m, s}}:
      String.eq(p, ps)

# a spin's body: the def's, or none where a native takes its place (a
# native's def is flat by Ca's flat.go whatever its body: Float32.add's
# body calls defs that are not, and is never emitted as a spin)
def spin.body(nat: Bool, +h: H.H, +T: H.H, +vals: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, +sc: E.Sc, +ms: E.EmSt) -> E.EmSt:
  match nat:
    case True{}:
      F.sc.park(sc, ms)
    case False{}:
      run.body(h, T, vals, dst, sc, ms)

# a spin's unit: emit_open(k) (its segment native, named name), its body
# put into o[...], then its text and head; its segment last
def unit.spin(+name: String, +k: String, +ms: E.EmSt) -> E.EmSt:
  +o = emit.open(k, False{}, E.emst.unit.start(ms, "spin " ++ k))
  +sc0 = op.sc(o)
  +sg0 = E.seg.as.spin(E.sc.seg(sc0), name)
  +sc = E.sc.set.seg(sc0, sg0)
  +ret = E.seg.ret(sg0)
  +dst = E.val.new(o.ws(Cb.lay.ks(ret), 0), ret, Nil{}, False{})
  +es0 = E.emst.es(op.ms(o))
  +T = td.T(Cb.bk.td(Ca.es.bk(es0), k))
  +nat = Cb.bk.ef(Ca.es.bk(es0), "native " ++ k)
  +ms1 = spin.body(nat.fits(nat, spin.params(E.seg.ks(sg0), 0, es0)), op.h(o), T, op.vals(o), Some{dst}, sc, op.ms(o))
  +seg = F.ms.seg.get(ms1, sg0)
  +es = E.emst.es(ms1)
  +ks = E.seg.ks(seg)
  +spin = E.seg.spin(seg)
  +pre = List.append(&2, String, spin.hs(ks, 0, es), List.append(&2, String, E.seg.take(seg), [Bool.pick(String, spin, "WL_SPIN", "for (;;) {")]))
  +ps = spin.params(ks, 0, es)
  +body = nat.body(nat, ps, List.append(&2, String, E.seg.text(pre, 1), List.append(&2, String, E.seg.text(E.seg.lines(seg), 2), ["  break;", "  }", "  return 1;", "}"])))
  +text = String.join(body, "\n")
  +q = Bool.pick(String, Nat.is_lt(Nat.add(u16.len(text, 0n), 1n), SPIN_FAR()), "INLINE", Bool.pick(String, Bool.and(spin, f32.go(text, True{})), "FAR", "DFAR"))
  +head = q ++ " Term " ++ name ++ "(Env e, THR Term* o" ++ ps ++ ")"
  +sl = E.emst.alloc.slot(ms1)
  E.emst.put.seg(E.um.ms(sl), seg.set.slot(E.seg.fin.spin(seg, head, (head ++ " {") <> body), E.um.u(sl)))

# c_units
# -------

type UoM is Data:
  UoM{uo: E.UnitOut, ms: E.EmSt}

def uom.uo(+r: UoM) -> E.UnitOut:
  match r:
    case UoM{uo, ms}:
      uo

def uom.ms(+r: UoM) -> E.EmSt:
  match r:
    case UoM{uo, ms}:
      ms

type PassR is Data:
  PassR{ms: E.EmSt, outs: Map<&2, E.UnitOut>}

def passr.ms(+r: PassR) -> E.EmSt:
  match r:
    case PassR{ms, outs}:
      ms

def passr.outs(+r: PassR) -> Map<&2, E.UnitOut>:
  match r:
    case PassR{ms, outs}:
      outs

type CuR is Data:
  CuR{ms: E.EmSt, us: List<&2, E.UnitOut>}

def cur.ms(+r: CuR) -> E.EmSt:
  match r:
    case CuR{ms, us}:
      ms

def cur.us(+r: CuR) -> List<&2, E.UnitOut>:
  match r:
    case CuR{ms, us}:
      us

def unit.emit(u: Ca.Uk, +ms: E.EmSt) -> UoM:
  match u:
    case Ca.UkDef{+k, ffi}:
      +m = unit.def(ffi, k, ms)
      UoM{E.emst.unit.finish(m), m}
    case Ca.UkSpin{key, +name, +k}:
      +m = unit.spin(name, k, ms)
      UoM{E.emst.unit.finish(m), m}

def uk.name(u: Ca.Uk) -> String:
  match u:
    case Ca.UkDef{k, ffi}:
      k
    case Ca.UkSpin{key, name, k}:
      key

# one pass: FL.units.forEach(unit_emit), a unit added meanwhile emitted in
# the same pass; each unit's output kept by its name
def uk.at(+ms: E.EmSt, +i: Nat) -> Maybe<&2, Ca.Uk>:
  List.get(&2, Ca.Uk, Ca.es.uks(E.emst.es(ms)), i)

# m: the i-th unit, if any
def pass.go(+fuel: Nat, m: Maybe<&2, Ca.Uk>, +i: Nat, +ms: E.EmSt, +outs: Map<&2, E.UnitOut>) -> PassR:
  match fuel m:
    case 0n _:
      PassR{ms, outs}
    case _ None{}:
      PassR{ms, outs}
    case 1n+f Some{+u}:
      +r = unit.emit(u, ms)
      +m2 = uom.ms(r)
      +i2 = Nat.add(i, 1n)
      pass.go(f, uk.at(m2, i2), i2, m2, Map.set(&2, E.UnitOut, outs, uk.name(u), uom.uo(r)))

def lents.of(us: List<&2, Ca.Uk>, +outs: Map<&2, E.UnitOut>) -> List<&2, String>:
  match us:
    case Nil{}:
      Nil{}
    case Con{u, r}:
      +l = Maybe.default(&2, List<&2, String>, Maybe.bind(&2, E.UnitOut, List<&2, String>, C.mp.find(E.UnitOut, outs, uk.name(u)), x => Some{Cb.os.list(E.uout.lent(x))}), Nil{})
      List.append(&2, String, l, lents.of(r, outs))

def lends.of(us: List<&2, Ca.Uk>, +outs: Map<&2, E.UnitOut>) -> List<&2, Ca.Edge>:
  match us:
    case Nil{}:
      Nil{}
    case Con{u, r}:
      +l = Maybe.default(&2, List<&2, Ca.Edge>, Maybe.bind(&2, E.UnitOut, List<&2, Ca.Edge>, C.mp.find(E.UnitOut, outs, uk.name(u)), x => Some{E.uout.lends(x)}), Nil{})
      List.append(&2, Ca.Edge, l, lends.of(r, outs))

def own.args(bs: List<&2, Bool>, +k: String, +i: U32, +lent: Map<&2, Bool>, +es: Ca.Es) -> Ca.Es:
  match bs:
    case Nil{}:
      es
    case Con{b, r}:
      +key = Ca.arg.key(k, i)
      +add = Bool.and(b, Bool.not(C.mp.has(Bool, lent, key)))
      +es2 = Bool.pick(Ca.Es, add, Ca.bes.es(Ca.fact.add(es, "own", key)), es)
      own.args(r, k, (i + 1 : U32), lent, es2)

# brw_of(k).forEach((b, i) => b && !lent.has(arg_key(k, i)) &&
# fact_add("own", arg_key(k, i)))
def own.defs(ks: List<&2, String>, +lent: Map<&2, Bool>, +es: Ca.Es) -> Ca.Es:
  match ks:
    case Nil{}:
      es
    case Con{+k, r}:
      +br = Ca.brw.of(es, k)
      own.defs(r, lent, own.args(Ca.bses.zs(br), k, 0, lent, Ca.bses.es(br)))

def done.of(ks: List<&2, String>, +bk: Cb.Bk, +ffi: Bool) -> List<&2, String>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, +r}:
      +td = Cb.bk.td(bk, k)
      +hit = Bool.pick(Bool, ffi, Cb.td.foreign(td), Cb.td.done(td))
      +tl = done.of(r, bk, ffi)
      Bool.pick(List<&2, String>, hit, k <> tl, tl)

def es.facts.n(+e: Ca.Es) -> Nat:
  match e:
    case Ca.Es{bk, st, srcs, deps, flats, bangs, sites, effs, fids, ids, taken, locals, facts, fn_cnt, heat, wh, uks, um, tabs, tm, lits, img, img_n, ty_opens, holds_m, err}:
      Map.size(&2, Bool, facts)

def es.units.add(ks: List<&2, String>, +ffi: Bool, +e: Ca.Es) -> Ca.Es:
  match ks:
    case Nil{}:
      e
    case Con{+k, r}:
      es.units.add(r, ffi, Ca.es.uk.add(e, k, Ca.UkDef{k, ffi}))

def outs.list(us: List<&2, Ca.Uk>, +outs: Map<&2, E.UnitOut>) -> List<&2, E.UnitOut>:
  match us:
    case Nil{}:
      Nil{}
    case Con{u, r}:
      +tl = outs.list(r, outs)
      Maybe.default(&2, List<&2, E.UnitOut>, Maybe.bind(&2, E.UnitOut, List<&2, E.UnitOut>, C.mp.find(E.UnitOut, outs, uk.name(u)), x => Some{x <> tl}), tl)

# do { a pass; lent closed; own facts } while a pass added a fact
type RoundR is Data:
  RoundR{ms: E.EmSt, us: List<&2, E.UnitOut>, again: Bool}

def rr.ms(+r: RoundR) -> E.EmSt:
  match r:
    case RoundR{ms, us, again}:
      ms

def rr.us(+r: RoundR) -> List<&2, E.UnitOut>:
  match r:
    case RoundR{ms, us, again}:
      us

def rr.again(+r: RoundR) -> Bool:
  match r:
    case RoundR{ms, us, again}:
      again

# one round: a pass, lent closed, own facts; again if it added a fact
def round(+ms: E.EmSt) -> RoundR:
  +was = es.facts.n(E.emst.es(ms))
  +pr = pass.go(4294967295n, uk.at(ms, 0n), 0n, ms, Map.new(&2, E.UnitOut))
  +m1 = passr.ms(pr)
  +outs = passr.outs(pr)
  +es1 = E.emst.es(m1)
  +us = Ca.es.uks(es1)
  +lent = Ca.graph.close(lents.of(us, outs), lends.of(us, outs))
  +es2 = own.defs(done.of(Ca.es.srcs(es1), Ca.es.bk(es1), False{}), lent, es1)
  +m2 = E.emst.set.es(m1, es2)
  RoundR{m2, outs.list(us, outs), Bool.not(Nat.is_eq(was, es.facts.n(es2)))}

# do { round } while again
def units.go(+fuel: Nat, again: Bool, +ms: E.EmSt, +us: List<&2, E.UnitOut>) -> CuR:
  match fuel again:
    case 0n _:
      CuR{ms, us}
    case _ False{}:
      CuR{ms, us}
    case 1n+f True{}:
      +r = round(ms)
      units.go(f, rr.again(r), rr.ms(r), rr.us(r))

# c_units(): each done def's unit (last first), each foreign def's, then
# the passes
def c.units(+ms: E.EmSt) -> CuR:
  +es = E.emst.es(ms)
  +srcs = Ca.es.srcs(es)
  +bk = Ca.es.bk(es)
  +es1 = es.units.add(List.reverse(&2, String, done.of(srcs, bk, False{})), False{}, es)
  +es2 = es.units.add(done.of(srcs, bk, True{}), True{}, es1)
  units.go(1000n, True{}, E.emst.set.es(ms, es2), Nil{})

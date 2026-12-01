import Base
import ./Text.bend as T
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Check.bend as K
import ./Cb.bend as Cb
import ./Ca.bend as Ca

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Em1: the C emitter's segments, spares, nodes, layouts/values, arrays,
# bindings and alloc-hoisting chains (comp.ts L823-855, L1338-1717, L1970-1988,
# L2607-2636). Strictly below Em.bend's term/body machine.

# Core Emitter Data Types
# -----------------------

type Val is Data:
  Val{ws: List<&2, String>, lay: Cb.Lay, stat: Bool, rs: List<&2, Maybe<&2, String>>}

def val.ws(+v: Val) -> List<&2, String>:
  match v:
    case Val{ws, lay, stat, rs}:
      ws

def val.lay(+v: Val) -> Cb.Lay:
  match v:
    case Val{ws, lay, stat, rs}:
      lay

def val.stat(+v: Val) -> Bool:
  match v:
    case Val{ws, lay, stat, rs}:
      stat

def val.rs(+v: Val) -> List<&2, Maybe<&2, String>>:
  match v:
    case Val{ws, lay, stat, rs}:
      rs

type Bind is Data:
  Bind{val: Val, n: U32, A: H.H}

def bind.val(+b: Bind) -> Val:
  match b:
    case Bind{val, n, A}:
      val

def bind.n(+b: Bind) -> U32:
  match b:
    case Bind{val, n, A}:
      n

def bind.A(+b: Bind) -> H.H:
  match b:
    case Bind{val, n, A}:
      A

type Ub is Data:
  Ub{p: H.H, pid: U32, b: Bind}

type Spare is Data:
  Spare{cls: U32, name: String, taken: Bool}

type Frame is Data:
  Frame{pop: U32, at: List<&2, U32>}

type Seg is Data:
  Seg{
    slot: U32,
    fid: String,
    def_k: String,
    ret: Cb.Lay,
    rev_lines: List<&2, String>,
    params: List<&2, String>,
    ks: List<&2, Cb.Ki>,
    frame: Maybe<&2, Frame>,
    refs: Cb.Os,
    tab: U32,
    spin: Bool,
    fork: Bool,
    native: Bool,
    head: String
  }

def seg.slot(+s: Seg) -> U32:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      slot

def seg.fid.of(+s: Seg) -> String:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      fid

def seg.def(+s: Seg) -> String:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      def_k

def seg.ret(+s: Seg) -> Cb.Lay:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      ret

def seg.lines(+s: Seg) -> List<&2, String>:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      List.reverse(&2, String, rl)

def seg.rev_lines(+s: Seg) -> List<&2, String>:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      rl

def seg.params(+s: Seg) -> List<&2, String>:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      params

def seg.ks(+s: Seg) -> List<&2, Cb.Ki>:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      ks

def seg.frame(+s: Seg) -> Maybe<&2, Frame>:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      frame

def seg.refs(+s: Seg) -> List<&2, String>:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      Cb.os.list(refs)

def seg.tab(+s: Seg) -> U32:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      tab

def seg.spin(+s: Seg) -> Bool:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      spin

def seg.fork(+s: Seg) -> Bool:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      fork

def seg.native(+s: Seg) -> Bool:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      native

def seg.head(+s: Seg) -> String:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      head

def seg.set.lines(s: Seg, rl: List<&2, String>) -> Seg:
  match s:
    case Seg{slot, fid, def_k, ret, rl0, params, ks, frame, refs, tab, spin, fork, native, head}:
      Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}

def seg.set.tab(s: Seg, tab: U32) -> Seg:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab0, spin, fork, native, head}:
      Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}

def seg.set.spin(s: Seg, spin: Bool) -> Seg:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, s0, fork, native, head}:
      Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}

def seg.or.fork(s: Seg, z: Bool) -> Seg:
  match s:
    case Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, Bool.or(fork, z), native, head}

def seg.add.ref(s: Seg, +fid: String) -> Seg:
  match s:
    case Seg{slot, sfid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      Seg{slot, sfid, def_k, ret, rl, params, ks, frame, Cb.os.add(refs, fid), tab, spin, fork, native, head}

def seg.as.spin(s: Seg, fid: String) -> Seg:
  match s:
    case Seg{slot, sfid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, head}:
      Seg{slot, fid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, True{}, head}

def seg.fin.spin(s: Seg, head: String, lines: List<&2, String>) -> Seg:
  match s:
    case Seg{slot, sfid, def_k, ret, rl, params, ks, frame, refs, tab, spin, fork, native, h0}:
      Seg{slot, sfid, def_k, ret, List.reverse(&2, String, lines), params, ks, frame, refs, tab, spin, fork, native, head}

type Sc is Data:
  Sc{
    seg: Seg,
    spares: List<&2, Spare>,
    uses: List<&2, Ub>,
    rest: List<&2, H.H>,
    def_k: String
  }

def sc.seg(+s: Sc) -> Seg:
  match s:
    case Sc{seg, spares, uses, rest, def_k}:
      seg

def sc.spares(+s: Sc) -> List<&2, Spare>:
  match s:
    case Sc{seg, spares, uses, rest, def_k}:
      spares

def sc.uses(+s: Sc) -> List<&2, Ub>:
  match s:
    case Sc{seg, spares, uses, rest, def_k}:
      uses

def sc.rest(+s: Sc) -> List<&2, H.H>:
  match s:
    case Sc{seg, spares, uses, rest, def_k}:
      rest

def sc.def(+s: Sc) -> String:
  match s:
    case Sc{seg, spares, uses, rest, def_k}:
      def_k

def sc.set.seg(s: Sc, seg: Seg) -> Sc:
  match s:
    case Sc{s0, spares, uses, rest, def_k}:
      Sc{seg, spares, uses, rest, def_k}

def sc.set.spares(s: Sc, spares: List<&2, Spare>) -> Sc:
  match s:
    case Sc{seg, sp0, uses, rest, def_k}:
      Sc{seg, spares, uses, rest, def_k}

def sc.set.uses(s: Sc, uses: List<&2, Ub>) -> Sc:
  match s:
    case Sc{seg, spares, u0, rest, def_k}:
      Sc{seg, spares, uses, rest, def_k}

def sc.set.rest(s: Sc, rest: List<&2, H.H>) -> Sc:
  match s:
    case Sc{seg, spares, uses, r0, def_k}:
      Sc{seg, spares, uses, rest, def_k}

def sc.set.def(s: Sc, def_k: String) -> Sc:
  match s:
    case Sc{seg, spares, uses, rest, d0}:
      Sc{seg, spares, uses, rest, def_k}

type Fld is Data:
  FldHit{h: H.H}
  FldNull{}
  FldNone{}
  FldSame{}

type UnitOut is Data:
  UnitOut{
    name: String,
    segs: List<&2, Seg>,
    lent: Cb.Os,
    lends: List<&2, Ca.Edge>,
    clos: Cb.Os
  }

def uout.name(+u: UnitOut) -> String:
  match u:
    case UnitOut{name, segs, lent, lends, clos}:
      name

def uout.segs(+u: UnitOut) -> List<&2, Seg>:
  match u:
    case UnitOut{name, segs, lent, lends, clos}:
      segs

def uout.lent(+u: UnitOut) -> Cb.Os:
  match u:
    case UnitOut{name, segs, lent, lends, clos}:
      lent

def uout.lends(+u: UnitOut) -> List<&2, Ca.Edge>:
  match u:
    case UnitOut{name, segs, lent, lends, clos}:
      lends

def uout.clos(+u: UnitOut) -> Cb.Os:
  match u:
    case UnitOut{name, segs, lent, lends, clos}:
      clos

# EmSt: Ca.Es plus per-unit/per-open mutable state (unit segs by pre-order
# slot, unit n/lent/lends/clos, scope's shared fresh & fold fuel, FL.consts
# and FL.folds)
type EmSt is Data:
  EmSt{
    es: Ca.Es,
    uname: String,
    un: U32,
    segs_m: Map<&2, Seg>,
    segs_n: U32,
    lent: Cb.Os,
    lends: List<&2, Ca.Edge>,
    clos: Cb.Os,
    fresh: Map<&2, U32>,
    fuel_n: U32,
    consts: Map<&2, Val>,
    folds: Map<&2, Fld>,
    ab: Map<&2, List<&2, Spare>>
  }

type UM is Data:
  UM{u: U32, ms: EmSt}

def um.u(+r: UM) -> U32:
  match r:
    case UM{u, ms}:
      u

def um.ms(+r: UM) -> EmSt:
  match r:
    case UM{u, ms}:
      ms

type SM is Data:
  SM{s: String, ms: EmSt}

def sm.s(+r: SM) -> String:
  match r:
    case SM{s, ms}:
      s

def sm.ms(+r: SM) -> EmSt:
  match r:
    case SM{s, ms}:
      ms

type BM is Data:
  BM{z: Bool, ms: EmSt}

def bm.z(+r: BM) -> Bool:
  match r:
    case BM{z, ms}:
      z

def bm.ms(+r: BM) -> EmSt:
  match r:
    case BM{z, ms}:
      ms

type LayM is Data:
  LayM{l: Cb.Lay, ms: EmSt}

def laym.l(+r: LayM) -> Cb.Lay:
  match r:
    case LayM{l, ms}:
      l

def laym.ms(+r: LayM) -> EmSt:
  match r:
    case LayM{l, ms}:
      ms

type SegM is Data:
  SegM{seg: Seg, ms: EmSt}

def segm.seg(+r: SegM) -> Seg:
  match r:
    case SegM{seg, ms}:
      seg

def segm.ms(+r: SegM) -> EmSt:
  match r:
    case SegM{seg, ms}:
      ms

def FUEL_BIAS() -> U32:
  1000000

def FOLD_FUEL0() -> U32:
  1008192

def emst.new(es: Ca.Es) -> EmSt:
  EmSt{es, "", 0, Map.new(&2, Seg), 0, Cb.os.new(), Nil{}, Cb.os.new(), Map.new(&2, U32), FOLD_FUEL0(), Map.new(&2, Val), Map.new(&2, Fld), Map.new(&2, List<&2, Spare>)}

def emst.unit.start(m: EmSt, name: String) -> EmSt:
  match m:
    case EmSt{es, unm, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      EmSt{es, name, 0, Map.new(&2, Seg), 0, Cb.os.new(), Nil{}, Cb.os.new(), Map.new(&2, U32), FOLD_FUEL0(), consts, Map.new(&2, Fld), Map.new(&2, List<&2, Spare>)}

def emst.scope.reset(m: EmSt) -> EmSt:
  match m:
    case EmSt{es, unm, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      EmSt{es, unm, un, sm, sn, lent, lends, clos, Map.new(&2, U32), FOLD_FUEL0(), consts, folds, ab}

def emst.es(+m: EmSt) -> Ca.Es:
  match m:
    case EmSt{es, unm, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      es

def emst.set.es(m: EmSt, es: Ca.Es) -> EmSt:
  match m:
    case EmSt{e0, unm, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      EmSt{es, unm, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}

def emst.alloc.slot(m: EmSt) -> UM:
  match m:
    case EmSt{es, unm, un, sm, +sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      UM{sn, EmSt{es, unm, un, sm, (sn + 1 : U32), lent, lends, clos, fresh, fn, consts, folds, ab}}

def emst.put.seg(m: EmSt, +s: Seg) -> EmSt:
  match m:
    case EmSt{es, unm, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      EmSt{es, unm, un, Map.set(&2, Seg, sm, U32.show(seg.slot(s)), s), sn, lent, lends, clos, fresh, fn, consts, folds, ab}

def seg.opt.push(m: Maybe<&2, Seg>, acc: List<&2, Seg>) -> List<&2, Seg>:
  match m:
    case Some{x}:
      x <> acc
    case None{}:
      acc

def segs.collect.go(fuel: Nat, done: Bool, +i: U32, +sn: U32, +sm: Map<&2, Seg>, acc: List<&2, Seg>) -> List<&2, Seg>:
  match fuel done:
    case 0n _:
      List.reverse(&2, Seg, acc)
    case _ True{}:
      List.reverse(&2, Seg, acc)
    case 1n+f False{}:
      +acc2 = seg.opt.push(C.mp.find(Seg, sm, U32.show(i)), acc)
      +i2 = (i + 1 : U32)
      segs.collect.go(f, U32.is_ge(i2, sn), i2, sn, sm, acc2)

def emst.unit.finish(+m: EmSt) -> UnitOut:
  match m:
    case EmSt{es, uname, un, +sm, +sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      UnitOut{uname, segs.collect.go(4294967295n, U32.is_ge(0, sn), 0, sn, sm, Nil{}), lent, List.reverse(&2, Ca.Edge, lends), clos}

def emst.seg.name(m: EmSt, stem: String) -> SM:
  match m:
    case EmSt{es, +uname, +un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      SM{uname ++ "$" ++ stem ++ U32.show(un), EmSt{es, uname, (un + 1 : U32), sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}}

def emst.add.clo(m: EmSt, +fid: String) -> EmSt:
  match m:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      EmSt{es, uname, un, sm, sn, lent, lends, Cb.os.add(clos, fid), fresh, fn, consts, folds, ab}

def emst.add.lent(m: EmSt, +at: String) -> EmSt:
  match m:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      EmSt{es, uname, un, sm, sn, Cb.os.add(lent, at), lends, clos, fresh, fn, consts, folds, ab}

def emst.add.lend(m: EmSt, r: String, at: String) -> EmSt:
  match m:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      # comp.ts: lends.push([at, r]), then graph_close maps ([at, r]) => [r, at]
      EmSt{es, uname, un, sm, sn, lent, Ca.Edge{r, at} <> lends, clos, fresh, fn, consts, folds, ab}

def emst.fuel.dec(m: EmSt) -> BM:
  match m:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, +fn, consts, folds, ab}:
      +fn2 = (fn - 1 : U32)
      BM{U32.is_lt(fn2, FUEL_BIAS()), EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn2, consts, folds, ab}}

def emst.fuel.neg(+m: EmSt) -> Bool:
  match m:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      U32.is_lt(fn, FUEL_BIAS())

def fld.opt(m: Maybe<&2, Fld>) -> Maybe<&2, Fld>:
  match m:
    case Some{FldNone{}}:
      None{}
    case other:
      other

def emst.fold.get(+m: EmSt, +key: String) -> Maybe<&2, Fld>:
  match m:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      fld.opt(C.mp.find(Fld, folds, key))

def emst.fold.set(m: EmSt, +key: String, v: Fld) -> EmSt:
  match m:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, consts, Map.set(&2, Fld, folds, key, v), ab}

def emst.fold.del(m: EmSt, +key: String) -> EmSt:
  emst.fold.set(m, key, FldNone{})

def emst.const.get(+m: EmSt, +key: String) -> Maybe<&2, Val>:
  match m:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      C.mp.find(Val, consts, key)

def emst.const.set(m: EmSt, +key: String, v: Val) -> EmSt:
  match m:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      EmSt{es, uname, un, sm, sn, lent, lends, clos, fresh, fn, Map.set(&2, Val, consts, key, v), folds, ab}

# Result containers
type SSc is Data:
  SSc{s: String, sc: Sc, ms: EmSt}

def ssc.s(+r: SSc) -> String:
  match r:
    case SSc{s, sc, ms}:
      s

def ssc.sc(+r: SSc) -> Sc:
  match r:
    case SSc{s, sc, ms}:
      sc

def ssc.ms(+r: SSc) -> EmSt:
  match r:
    case SSc{s, sc, ms}:
      ms

type LsSc is Data:
  LsSc{ss: List<&2, String>, sc: Sc, ms: EmSt}

def lssc.ss(+r: LsSc) -> List<&2, String>:
  match r:
    case LsSc{ss, sc, ms}:
      ss

def lssc.sc(+r: LsSc) -> Sc:
  match r:
    case LsSc{ss, sc, ms}:
      sc

def lssc.ms(+r: LsSc) -> EmSt:
  match r:
    case LsSc{ss, sc, ms}:
      ms

type VSc is Data:
  VSc{v: Val, sc: Sc, ms: EmSt}

def vsc.v(+r: VSc) -> Val:
  match r:
    case VSc{v, sc, ms}:
      v

def vsc.sc(+r: VSc) -> Sc:
  match r:
    case VSc{v, sc, ms}:
      sc

def vsc.ms(+r: VSc) -> EmSt:
  match r:
    case VSc{v, sc, ms}:
      ms

type VsSc is Data:
  VsSc{vs: List<&2, Val>, sc: Sc, ms: EmSt}

def vssc.vs(+r: VsSc) -> List<&2, Val>:
  match r:
    case VsSc{vs, sc, ms}:
      vs

def vssc.sc(+r: VsSc) -> Sc:
  match r:
    case VsSc{vs, sc, ms}:
      sc

def vssc.ms(+r: VsSc) -> EmSt:
  match r:
    case VsSc{vs, sc, ms}:
      ms

type ScM is Data:
  ScM{sc: Sc, ms: EmSt}

def scm.sc(+r: ScM) -> Sc:
  match r:
    case ScM{sc, ms}:
      sc

def scm.ms(+r: ScM) -> EmSt:
  match r:
    case ScM{sc, ms}:
      ms

# name_local, file_push, lay_c, seg_new, seg_take, seg_ref, seg_clo
# -----------------------------------------------------------------

def name.local(sc: Sc, ms: EmSt, +k: String) -> SSc:
  match ms:
    case EmSt{es, uname, un, sm, sn, lent, lends, clos, +fresh, fn, consts, folds, ab}:
      +base = Ca.clean.base(k)
      +n = C.mp.get(U32, 0, fresh, base)
      +nm = "_" ++ base ++ "_" ++ U32.show(n)
      +es2 = Ca.es.local.set(es, nm, k)
      SSc{nm, sc, EmSt{es2, uname, un, sm, sn, lent, lends, clos, Map.set(&2, U32, fresh, base, (n + 1 : U32)), fn, consts, folds, ab}}

def indent.go(n: Nat, acc: String) -> String:
  match n:
    case 0n:
      acc
    case 1n+r:
      indent.go(r, "  " ++ acc)

def indent(tab: U32) -> String:
  indent.go(U32.to_nat(tab), "")

def seg.text.go(lines: List<&2, String>, +pre: String) -> List<&2, String>:
  match lines:
    case Nil{}:
      Nil{}
    case Con{l, r}:
      (pre ++ l) <> seg.text.go(r, pre)

def seg.text(lines: List<&2, String>, tab: U32) -> List<&2, String>:
  seg.text.go(lines, indent(tab))

def push.rev(ls: List<&2, String>, +pre: String, rl: List<&2, String>) -> List<&2, String>:
  match ls:
    case Nil{}:
      rl
    case Con{l, r}:
      push.rev(r, pre, (pre ++ l) <> rl)

def file.push(+sc: Sc, lines: List<&2, String>) -> Sc:
  +sg = sc.seg(sc)
  +pre = indent(seg.tab(sg))
  sc.set.seg(sc, seg.set.lines(sg, push.rev(lines, pre, seg.rev_lines(sg))))

def lay.c(k: Cb.Ki) -> String:
  match k:
    case Cb.KW{}:
      "u32"
    case _:
      "Term"

def vals.ws(vs: List<&2, Val>) -> List<&2, String>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, r}:
      List.append(&2, String, val.ws(v), vals.ws(r))

def vals.ks(vs: List<&2, Val>) -> List<&2, Cb.Ki>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, r}:
      List.append(&2, Cb.Ki, Cb.lay.ks(val.lay(v)), vals.ks(r))

def seg.fid.if(empty: Bool, +name: String, +ms: EmSt) -> SM:
  match empty:
    case True{}:
      SM{"", ms}
    case False{}:
      +sr = Ca.seg.fid(name, emst.es(ms))
      SM{Ca.ses.s(sr), emst.set.es(ms, Ca.ses.es(sr))}

def seg.new(slot: U32, +name: String, ret: Cb.Lay, +vals: List<&2, Val>, frame: Maybe<&2, Frame>, ms: EmSt) -> SegM:
  +fr = seg.fid.if(String.is_empty(name), name, ms)
  SegM{Seg{slot, sm.s(fr), name, ret, Nil{}, vals.ws(vals), vals.ks(vals), frame, Cb.os.new(), 0, False{}, False{}, False{}, ""}, sm.ms(fr)}

# a stack offset, a U32 read as a signed 32-bit word (comp.ts's at may be
# below the frame's top)
def i32.show(+v: U32) -> String:
  Bool.pick(String, U32.is_ge(v, 2147483648), "-" ++ U32.show((0 - v : U32)), U32.show(v))

def take.params(ps: List<&2, String>, ks: List<&2, Cb.Ki>, +at: List<&2, U32>, +alen: Nat, +i: Nat) -> List<&2, String>:
  match ps ks:
    case Con{p, pr} Con{kd, kr}:
      +rhs = Bool.pick(String, Nat.is_lt(i, alen), "STK(" ++ i32.show(Ca.list.nth(U32, at, i, 0)) ++ ")", "r" ++ Nat.show(Nat.sub(i, alen)))
      (lay.c(kd) ++ " " ++ p ++ " = " ++ rhs ++ ";") <> take.params(pr, kr, at, alen, (i + 1n : Nat))
    case _ _:
      Nil{}

def seg.take.fr(fr: Maybe<&2, Frame>, params: List<&2, String>, ks: List<&2, Cb.Ki>) -> List<&2, String>:
  match fr:
    case Some{Frame{+pop, +at}}:
      +hd : List<&2, String> = Bool.pick(List<&2, String>, U32.is_gt(pop, 0), ["WL_POPN(" ++ U32.show(pop) ++ ");"], Nil{})
      List.append(&2, String, hd, take.params(params, ks, at, List.length(&2, U32, at), 0n))
    case None{}:
      take.params(params, ks, Nil{}, 0n, 0n)

def seg.take(+seg: Seg) -> List<&2, String>:
  seg.take.fr(seg.frame(seg), seg.params(seg), seg.ks(seg))

def seg.ref(+sc: Sc, +fid: String) -> Sc:
  sc.set.seg(sc, seg.add.ref(sc.seg(sc), fid))

# Spares and Nodes
# ----------------

def spare.free(sc: Sc, s: Spare) -> Sc:
  match s:
    case Spare{cls, name, taken}:
      +fn = Bool.pick(String, taken, "spare_free", "heap_free")
      file.push(sc, [fn ++ "(e, " ++ U32.show(cls) ++ ", " ++ name ++ ");"])

def spare.flush.go(ss: List<&2, Spare>, sc: Sc) -> Sc:
  match ss:
    case Nil{}:
      sc
    case Con{s, r}:
      spare.flush.go(r, spare.free(sc, s))

def spare.flush(+sc: Sc) -> Sc:
  +rev = List.reverse(&2, Spare, sc.spares(sc))
  spare.flush.go(rev, sc.set.spares(sc, Nil{}))

def fill.lines(+nd: String, exprs: List<&2, String>, +seal: Bool, +j: U32) -> List<&2, String>:
  match exprs:
    case Nil{}:
      Nil{}
    case Con{+w, r}:
      +rhs = Bool.pick(String, seal, "rfc_seal(e, " ++ w ++ ")", w)
      ("e.mem[" ++ nd ++ " + " ++ U32.show(j) ++ "] = " ++ rhs ++ ";") <> fill.lines(nd, r, seal, (j + 1 : U32))

def node.fill(sc: Sc, ms: EmSt, k: String, alloc: String, exprs: List<&2, String>, seal: Bool) -> SSc:
  +nr = name.local(sc, ms, k)
  +nd = ssc.s(nr)
  +sc2 = file.push(ssc.sc(nr), ("u64 " ++ nd ++ " = " ++ alloc ++ ";") <> fill.lines(nd, exprs, seal, 0))
  SSc{nd, sc2, ssc.ms(nr)}

def seg.clo.words(empty: Bool, sc2: Sc, ms2: EmSt, +fid: String, wlen: U32, words: List<&2, String>) -> SSc:
  match empty:
    case True{}:
      SSc{"term_clo(" ++ fid ++ ", 0)", sc2, ms2}
    case False{}:
      +nr = node.fill(sc2, ms2, "nd", "heap_alloc(e, " ++ U32.show(Ca.cls.fit(wlen)) ++ ")", words, False{})
      SSc{"term_clo(" ++ fid ++ ", " ++ ssc.s(nr) ++ ")", ssc.sc(nr), ssc.ms(nr)}

def seg.clo(sc: Sc, ms: EmSt, +fid: String, +words: List<&2, String>) -> SSc:
  +ms2 = emst.add.clo(ms, fid)
  +sc2 = seg.ref(sc, fid)
  +wlen = U32.from_nat(List.length(&2, String, words))
  seg.clo.words(U32.is_eq(wlen, 0), sc2, ms2, fid, wlen, words)

# emit_hold and emit_alias
# ------------------------

def kd.at(ks: List<&2, Cb.Ki>, i: Nat) -> Cb.Ki:
  Ca.list.nth(Cb.Ki, ks, i, Cb.KD{})

def emit.hold.go(exprs: List<&2, String>, +k: String, +ks: List<&2, Cb.Ki>, +i: Nat, acc: List<&2, String>, sc: Sc, ms: EmSt) -> LsSc:
  match exprs:
    case Nil{}:
      LsSc{List.reverse(&2, String, acc), sc, ms}
    case Con{ex, r}:
      +nr = name.local(sc, ms, k)
      +al = ssc.s(nr)
      +sc2 = file.push(ssc.sc(nr), [lay.c(kd.at(ks, i)) ++ " " ++ al ++ " = " ++ ex ++ ";"])
      emit.hold.go(r, k, ks, (i + 1n : Nat), al <> acc, sc2, ssc.ms(nr))

def emit.hold(sc: Sc, ms: EmSt, exprs: List<&2, String>, k: String, ks: List<&2, Cb.Ki>) -> LsSc:
  emit.hold.go(exprs, k, ks, 0n, Nil{}, sc, ms)

def alias.one(+hr: LsSc) -> SSc:
  SSc{Ca.list.nth(String, lssc.ss(hr), 0n, ""), lssc.sc(hr), lssc.ms(hr)}

def emit.alias.at(known: Bool, sc: Sc, ms: EmSt, +e: String, k: String, ks: List<&2, Cb.Ki>) -> SSc:
  match known:
    case True{}:
      SSc{e, sc, ms}
    case False{}:
      alias.one(emit.hold(sc, ms, [e], k, ks))

def emit.alias(sc: Sc, +ms: EmSt, +e: String, k: String, ks: List<&2, Cb.Ki>) -> SSc:
  emit.alias.at(Ca.es.local.has(emst.es(ms), e), sc, ms, e, k, ks)

# ctr_build (comp.ts L823-845)
# ----------------------------

type SpTake is Data:
  SpTake{sp: Maybe<&2, Spare>, rest: List<&2, Spare>}

def sptake.sp(+t: SpTake) -> Maybe<&2, Spare>:
  match t:
    case SpTake{sp, rest}:
      sp

def sptake.rest(+t: SpTake) -> List<&2, Spare>:
  match t:
    case SpTake{sp, rest}:
      rest

def spare.head.eq(ss: List<&2, Spare>, cls: U32) -> Bool:
  match ss:
    case Con{Spare{c, name, taken}, r}:
      U32.is_eq(c, cls)
    case Nil{}:
      False{}

def spare.take.go(ss: List<&2, Spare>, hit: Bool, +cls: U32, acc: List<&2, Spare>) -> SpTake:
  match ss hit:
    case Nil{} _:
      SpTake{None{}, List.reverse(&2, Spare, acc)}
    case Con{sp, r} True{}:
      SpTake{Some{sp}, List.append(&2, Spare, List.reverse(&2, Spare, acc), r)}
    case Con{sp, +r} False{}:
      spare.take.go(r, spare.head.eq(r, cls), cls, sp <> acc)

def spare.take(+ss: List<&2, Spare>, +cls: U32) -> SpTake:
  spare.take.go(ss, spare.head.eq(ss, cls), cls, Nil{})

def ctr.src.add(m: Maybe<&2, W.Cr>, es: Ca.Es) -> Ca.Es:
  match m:
    case Some{W.Cr{k, n, T, f}}:
      Ca.es.src.add(es, f)
    case None{}:
      es

def is.single.w32(ks: List<&2, Cb.Ki>) -> Bool:
  match ks:
    case Con{Cb.KW{}, Nil{}}:
      True{}
    case _:
      False{}

def spare.got(sp: Maybe<&2, Spare>, +alloc: String) -> String:
  match sp:
    case None{}:
      alloc
    case Some{Spare{c, +nm, True{}}}:
      nm ++ " >= HEAP_OFF ? " ++ nm ++ " : " ++ alloc
    case Some{Spare{c, nm, False{}}}:
      nm

def ctr.build.dyn(+tk: SpTake, +sc: Sc, +ms: EmSt, cid: String, +k: String, exprs: List<&2, String>, +cls: U32) -> SSc:
  +alloc = "heap_alloc(e, " ++ U32.show(cls) ++ ")"
  +got = spare.got(sptake.sp(tk), alloc)
  +seal = Ca.fact(emst.es(ms), "ctr", k)
  +nr = node.fill(sc.set.spares(sc, sptake.rest(tk)), ms, "nd", got, exprs, seal)
  SSc{"term_ctr(" ++ cid ++ ", " ++ ssc.s(nr) ++ ")", ssc.sc(nr), ssc.ms(nr)}

def ctr.build.box(stat: Bool, +sc: Sc, +ms: EmSt, cid: String, +k: String, +exprs: List<&2, String>) -> SSc:
  match stat:
    case True{}:
      +fa = Ca.fact.add(emst.es(ms), "stat", k)
      +lr = Ca.es.lit(Ca.bes.es(fa), exprs)
      SSc{"term_ctr(" ++ cid ++ ", STAT_OFF + " ++ U32.show(Ca.ues.u(lr)) ++ ")", sc, emst.set.es(ms, Ca.ues.es(lr))}
    case False{}:
      +cls = Ca.cls.fit(U32.from_nat(List.length(&2, String, exprs)))
      ctr.build.dyn(spare.take(sc.spares(sc), cls), sc, ms, cid, k, exprs, cls)

def ctr.build.pak(pak: Bool, stat: Bool, sc: Sc, ms2: EmSt, cid: String, k: String, +exprs: List<&2, String>) -> SSc:
  match pak:
    case True{}:
      SSc{"term_pak(" ++ cid ++ ", " ++ Ca.list.nth(String, exprs, 0n, "0") ++ ")", sc, ms2}
    case False{}:
      ctr.build.box(stat, sc, ms2, cid, k, exprs)

def ctr.build(sc: Sc, +ms: EmSt, +k: String, +exprs: List<&2, String>, stat: Bool) -> SSc:
  +es0 = emst.es(ms)
  +es1 = ctr.src.add(Cb.bk.cr(Ca.es.bk(es0), k), es0)
  +cr = Ca.cid.mac(k, es1)
  +cid = Ca.ses.s(cr)
  +nr = Ca.es.node(Ca.ses.es(cr), k)
  +ms2 = emst.set.es(ms, Ca.layes.es(nr))
  +pak = Bool.or(is.single.w32(Cb.lay.ks(Ca.layes.l(nr))), Nat.is_eq(List.length(&2, String, exprs), 0n))
  ctr.build.pak(pak, stat, sc, ms2, cid, k, exprs)

# Alloc-hoisting emit_chain helper (comp.ts L2607-2636)
# -----------------------------------------------------

def skip.spaces(cs: List<&2, U32>) -> List<&2, U32>:
  match cs:
    case Con{32, r}:
      skip.spaces(r)
    case cs2:
      cs2

def head.is_alnum(cs: List<&2, U32>) -> Bool:
  match cs:
    case Con{c, r}:
      Cb.is.alnum(c)
    case Nil{}:
      False{}

def skip.ident.go(cs: List<&2, U32>, ok: Bool) -> List<&2, U32>:
  match cs ok:
    case Con{c, +r} True{}:
      skip.ident.go(r, head.is_alnum(r))
    case cs2 _:
      cs2

def skip.ident(+cs: List<&2, U32>) -> List<&2, U32>:
  skip.ident.go(cs, head.is_alnum(cs))

type DigSplit is Data:
  DigSplit{ds: List<&2, U32>, rest: List<&2, U32>}

def head.is_digit(cs: List<&2, U32>) -> Bool:
  match cs:
    case Con{+c, r}:
      Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57))
    case Nil{}:
      False{}

def take.digits.go(cs: List<&2, U32>, is_d: Bool, acc: List<&2, U32>) -> DigSplit:
  match cs is_d:
    case Nil{} _:
      DigSplit{List.reverse(&2, U32, acc), Nil{}}
    case Con{c, +r} True{}:
      take.digits.go(r, head.is_digit(r), c <> acc)
    case Con{c, r} False{}:
      DigSplit{List.reverse(&2, U32, acc), Con{c, r}}

def take.digits(+cs: List<&2, U32>) -> DigSplit:
  take.digits.go(cs, head.is_digit(cs), Nil{})

def match.lit.prefix(cs: List<&2, U32>, pat: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match cs pat:
    case rest Nil{}:
      Some{rest}
    case Con{c, cr} Con{p, pr}:
      Bool.pick(Maybe<&2, List<&2, U32>>, U32.is_eq(p, c), match.lit.prefix(cr, pr), None{})
    case _ _:
      None{}

def alloc.after.eq.at(dr: DigSplit) -> Maybe<&2, String>:
  match dr:
    case DigSplit{Con{d0, dr0}, Con{41, Con{59, Nil{}}}}:
      Some{"heap_alloc(e, " ++ T.str.cps(Con{d0, dr0}) ++ ")"}
    case _:
      None{}

def alloc.after.eq(m: Maybe<&2, List<&2, U32>>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{cs}:
      alloc.after.eq.at(take.digits(cs))

def alloc.line1.id(moved: Bool, after_id: List<&2, U32>) -> Maybe<&2, String>:
  match moved:
    case False{}:
      None{}
    case True{}:
      alloc.after.eq(match.lit.prefix(after_id, T.cps.of(" = heap_alloc(e, ")))

def alloc.line1.u64(m: Maybe<&2, List<&2, U32>>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{+cs}:
      +after_id = skip.ident(cs)
      alloc.line1.id(Bool.not(Nat.is_eq(List.length(&2, U32, cs), List.length(&2, U32, after_id))), after_id)

def alloc.line1(l: String) -> Maybe<&2, String>:
  +cs = skip.spaces(T.cps.of(l))
  alloc.line1.u64(match.lit.prefix(cs, T.cps.of("u64 ")))

def line.forbids(+l: String) -> Bool:
  Bool.or(String.contains(l, "heap_alloc"), String.contains(l, "{"))

def rest.forbids(ls: List<&2, String>) -> Bool:
  match ls:
    case Nil{}:
      False{}
    case Con{l, r}:
      Bool.or(line.forbids(l), rest.forbids(r))

# Matches /^ *u64 \w+ = (heap_alloc\(e, \d+\));(?![^]*(heap_alloc|\{))/
def arm.alloc(arm_lines: List<&2, String>) -> Maybe<&2, String>:
  match arm_lines:
    case Nil{}:
      None{}
    case Con{l0, rest}:
      Bool.pick(Maybe<&2, String>, rest.forbids(rest), None{}, alloc.line1(l0))

def str.rep1.go(cs: List<&2, U32>, m: Maybe<&2, List<&2, U32>>, +pat: List<&2, U32>, +rep: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match cs m:
    case cs2 Some{after}:
      List.append(&2, U32, List.reverse(&2, U32, acc), List.append(&2, U32, rep, after))
    case Nil{} None{}:
      List.reverse(&2, U32, acc)
    case Con{c, +r} None{}:
      str.rep1.go(r, match.lit.prefix(r, pat), pat, rep, c <> acc)

def str.replace.once(s: String, pat: String, rep: String) -> String:
  +cs = T.cps.of(s)
  +ps = T.cps.of(pat)
  T.str.cps(str.rep1.go(cs, match.lit.prefix(cs, ps), ps, T.cps.of(rep), Nil{}))

def lines.replace(ls: List<&2, String>, +pat: String, +rep: String) -> List<&2, String>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{l, r}:
      str.replace.once(l, pat, rep) <> lines.replace(r, pat, rep)

def alloc.merge(first: Bool, cur: Maybe<&2, String>, got: Maybe<&2, String>) -> Maybe<&2, String>:
  match first cur got:
    case True{} _ g:
      g
    case False{} Some{+a} Some{b}:
      Bool.pick(Maybe<&2, String>, String.eq(a, b), Some{a}, None{})
    case _ _ _:
      None{}

def chain.head(+i: Nat, +last: Nat, +cond: String) -> String:
  Bool.pick(String, Nat.is_eq(i, last), "} else {",
    Bool.pick(String, Nat.is_eq(i, 0n), "if (" ++ cond ++ ") {", "} else if (" ++ cond ++ ") {"))

def chain.finish(all_al: Maybe<&2, String>, chain_ls: List<&2, String>, outer_rl: List<&2, String>, +sc: Sc, ms: EmSt) -> ScM:
  match all_al:
    case None{}:
      +sg = sc.seg(sc)
      ScM{sc.set.seg(sc, seg.set.lines(sg, List.append(&2, String, List.reverse(&2, String, chain_ls), outer_rl))), ms}
    case Some{+a}:
      +nr = name.local(sc, ms, "nd")
      +nd = ssc.s(nr)
      +sc2 = ssc.sc(nr)
      +sg = sc.seg(sc2)
      +decl = indent(seg.tab(sg)) ++ "u64 " ++ nd ++ " = " ++ a ++ ";"
      +hoisted : List<&2, String> = decl <> lines.replace(chain_ls, a, nd)
      ScM{sc.set.seg(sc2, seg.set.lines(sg, List.append(&2, String, List.reverse(&2, String, hoisted), outer_rl))), ssc.ms(nr)}

# Values: val_new, val_arm, val_own, val_to, val_box, val_unbox, node_fields
# --------------------------------------------------------------------------

def rs.norm(ws: List<&2, String>, ks: List<&2, Cb.Ki>, rs: List<&2, Maybe<&2, String>>) -> List<&2, Maybe<&2, String>>:
  match ws ks rs:
    case Con{w, wr} Con{Cb.KB{}, kr} Con{r0, rr}:
      r0 <> rs.norm(wr, kr, rr)
    case Con{w, wr} Con{Cb.KB{}, kr} Nil{}:
      None{} <> rs.norm(wr, kr, Nil{})
    case Con{w, wr} Con{kd, kr} Con{r0, rr}:
      None{} <> rs.norm(wr, kr, rr)
    case Con{w, wr} Con{kd, kr} Nil{}:
      None{} <> rs.norm(wr, kr, Nil{})
    case _ _ _:
      Nil{}

def val.new(+ws: List<&2, String>, +lay: Cb.Lay, rs: List<&2, Maybe<&2, String>>, stat: Bool) -> Val:
  Val{ws, lay, stat, rs.norm(ws, Cb.lay.ks(lay), rs)}

def val.arm.slice(ls: List<&2, Cb.Lay>, +ws: List<&2, String>, +rs: List<&2, Maybe<&2, String>>, +at: Nat) -> List<&2, Val>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{+l, r}:
      +n = Cb.lay.n(l)
      +w_sub = List.take(&2, String, List.drop(&2, String, ws, at), n)
      +r_sub = List.take(&2, Maybe<&2, String>, List.drop(&2, Maybe<&2, String>, rs, at), n)
      val.new(w_sub, l, r_sub, False{}) <> val.arm.slice(r, ws, rs, Nat.add(at, n))

def val.arm(+v: Val, +k: String) -> List<&2, Val>:
  +ar = Cb.lay.ar(val.lay(v))
  +at = Bool.pick(Nat, Nat.is_gt(List.length(&2, Cb.Arm, ar), 1n), 1n, 0n)
  val.arm.slice(Cb.lay.arm.of(ar, k), val.ws(v), val.rs(v), at)

def arm0.name(ar: List<&2, Cb.Arm>) -> String:
  match ar:
    case Con{a, _}:
      Cb.arm.k(a)
    case Nil{}:
      ""

def val.arm0(+v: Val) -> List<&2, Val>:
  val.arm(v, arm0.name(Cb.lay.ar(val.lay(v))))

def val.hold.go(ws: List<&2, String>, ks: List<&2, Cb.Ki>, +k: String, acc: List<&2, String>, sc: Sc, ms: EmSt) -> LsSc:
  match ws ks:
    case Con{w, wr} Con{kd, kr}:
      +ar = emit.alias(sc, ms, w, k, [kd])
      val.hold.go(wr, kr, k, ssc.s(ar) <> acc, ssc.sc(ar), ssc.ms(ar))
    case _ _:
      LsSc{List.reverse(&2, String, acc), sc, ms}

def val.hold(sc: Sc, ms: EmSt, +v: Val, k: String) -> VSc:
  +lr = val.hold.go(val.ws(v), Cb.lay.ks(val.lay(v)), k, Nil{}, sc, ms)
  VSc{val.new(lssc.ss(lr), val.lay(v), val.rs(v), False{}), lssc.sc(lr), lssc.ms(lr)}

def val.own.step(r_opt: Maybe<&2, String>, at: Maybe<&2, String>, held: Bool, kd: Cb.Ki, +ms: EmSt) -> EmSt:
  match r_opt at held kd:
    case Some{r} Some{a} _ _:
      emst.add.lend(ms, r, a)
    case Some{r} None{} _ _:
      +fa = Ca.fact.add(emst.es(ms), "own", r)
      emst.set.es(ms, Ca.bes.es(fa))
    case None{} Some{a} False{} Cb.KB{}:
      +fa = Ca.fact.add(emst.es(ms), "own", a)
      emst.set.es(ms, Ca.bes.es(fa))
    case _ _ _ _:
      ms

def val.own.go(rs: List<&2, Maybe<&2, String>>, ks: List<&2, Cb.Ki>, +at: Maybe<&2, String>, +held: Bool, ms: EmSt) -> EmSt:
  match rs ks:
    case Con{ro, rr} Con{kd, kr}:
      val.own.go(rr, kr, at, held, val.own.step(ro, at, held, kd, ms))
    case _ _:
      ms

def val.own.ss(+v: Val, at: Maybe<&2, String>, held: Bool, sc: Sc, ms: EmSt) -> LsSc:
  LsSc{val.ws(v), sc, val.own.go(val.rs(v), Cb.lay.ks(val.lay(v)), at, held, ms)}

def owned.filter(ws: List<&2, String>, ks: List<&2, Cb.Ki>, rs: List<&2, Maybe<&2, String>>) -> List<&2, String>:
  match ws ks rs:
    case Con{w, wr} Con{Cb.KB{}, kr} Con{None{}, rr}:
      w <> owned.filter(wr, kr, rr)
    case Con{w, wr} Con{kd, kr} Con{ro, rr}:
      owned.filter(wr, kr, rr)
    case _ _ _:
      Nil{}

def val.owned(+v: Val) -> List<&2, String>:
  owned.filter(val.ws(v), Cb.lay.ks(val.lay(v)), val.rs(v))

def sink.lines(ws: List<&2, String>) -> List<&2, String>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, r}:
      ("term_sink(e, " ++ w ++ ");") <> sink.lines(r)

def val.sink(sc: Sc, v: Val) -> Sc:
  file.push(sc, sink.lines(val.owned(v)))

def lay.lazy(+v: Val, +lay: Cb.Lay) -> Bool:
  Bool.and(Cb.lay.is_box(val.lay(v)), Bool.and(Nat.is_gt(Cb.lay.n(lay), 1n), Bool.not(Cb.ki.has_box(Cb.lay.ks(lay)))))

# node_fields (comp.ts L1431-1460)
def nf.exprs(ks: List<&2, Cb.Ki>, +taken: Bool, +fb: String, +sp: String, +j: U32) -> List<&2, String>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{kd, kr}:
      +ex = Bool.pick(String, taken, fb ++ "[" ++ U32.show(j) ++ "]", "e.mem[" ++ sp ++ " + " ++ U32.show(j) ++ "]")
      ex <> nf.exprs(kr, taken, fb, sp, (j + 1 : U32))

def nf.fb(taken: Bool, sc: Sc, ms: EmSt, n: U32) -> SSc:
  match taken:
    case True{}:
      +nr = name.local(sc, ms, "fb")
      +fb = ssc.s(nr)
      SSc{fb, file.push(ssc.sc(nr), ["Term " ++ fb ++ "[" ++ U32.show(n) ++ "];"]), ssc.ms(nr)}
    case False{}:
      SSc{"", sc, ms}

def nf.spare(r_null: Bool, tail: Bool, +sc3: Sc, spare: Spare) -> Sc:
  match r_null tail:
    case True{} True{}:
      sc.set.spares(sc3, List.append(&2, Spare, sc.spares(sc3), [spare]))
    case True{} False{}:
      spare.free(sc3, spare)
    case False{} _:
      sc3

def node.fields.heap(sc: Sc, +ms: EmSt, +t: String, +r: Maybe<&2, String>, +k: String, tail: Bool, +node: Cb.Lay) -> VsSc:
  +ks = Cb.lay.ks(node)
  +n = U32.from_nat(List.length(&2, Cb.Ki, ks))
  +es0 = emst.es(ms)
  +r_null = Maybe.is_none(&2, String, r)
  +taken = Bool.and(r_null, Bool.or(Ca.fact(es0, "ctr", k), Ca.fact(es0, "stat", k)))
  +spr = name.local(sc, ms, "sp")
  +sp = ssc.s(spr)
  +fbr = nf.fb(taken, ssc.sc(spr), ssc.ms(spr), n)
  +fb = ssc.s(fbr)
  +rhs = Bool.pick(String, taken, "ctr_take(e, " ++ t ++ ", " ++ U32.show(n) ++ ", " ++ fb ++ ")",
    Bool.pick(String, r_null, "term_loc(" ++ t ++ ")", "term_peek(e.mem, " ++ t ++ ")"))
  +sc2 = file.push(ssc.sc(fbr), ["u64 " ++ sp ++ " = " ++ rhs ++ ";"])
  +hr = emit.hold(sc2, ssc.ms(fbr), nf.exprs(ks, taken, fb, sp, 0), "f", ks)
  +spare : Spare = Spare{Ca.cls.fit(n), sp, taken}
  +sc4 = nf.spare(r_null, tail, lssc.sc(hr), spare)
  +v = val.new(lssc.ss(hr), node, List.replicate(Maybe<&2, String>, List.length(&2, Cb.Ki, ks), r), False{})
  VsSc{val.arm0(v), sc4, lssc.ms(hr)}

def node.fields.at(packed: Bool, sc: Sc, ms2: EmSt, +t: String, r: Maybe<&2, String>, k: String, tail: Bool, +node: Cb.Lay) -> VsSc:
  match packed:
    case True{}:
      +ws = List.replicate(String, Cb.lay.n(node), "term_loc(" ++ t ++ ")")
      VsSc{val.arm0(val.new(ws, node, Nil{}, False{})), sc, ms2}
    case False{}:
      node.fields.heap(sc, ms2, t, r, k, tail, node)

def node.fields(sc: Sc, +ms: EmSt, t: String, r: Maybe<&2, String>, +k: String, tail: Bool) -> VsSc:
  +nr = Ca.es.node(emst.es(ms), k)
  +node = Ca.layes.l(nr)
  +ms2 = emst.set.es(ms, Ca.layes.es(nr))
  node.fields.at(Cb.lay.packed(node), sc, ms2, t, r, k, tail, node)

# Mutual value-conversion machine: val_to, val_arms, val_box, val_unbox
# ---------------------------------------------------------------------

type ArmCond is Data:
  ArmCond{k: String, cond: String}

type ArmClose is Data:
  ArmClose{ls: List<&2, String>, sc: Sc}

def aclose.ls(+c: ArmClose) -> List<&2, String>:
  match c:
    case ArmClose{ls, sc}:
      ls

def aclose.sc(+c: ArmClose) -> Sc:
  match c:
    case ArmClose{ls, sc}:
      sc

type Vj is Data:
  VjTo{v: Val, lay: Cb.Lay}
  VjWrapBox{}
  VjToList{vs: List<&2, Val>, ls: List<&2, Cb.Lay>, own_each: Bool, acc: List<&2, Val>}
  VjTo1{vr: List<&2, Val>, lr: List<&2, Cb.Lay>, own_each: Bool, acc: List<&2, Val>}
  VjBox{v: Val}
  VjBoxDone{k: String}
  VjBoxChain{arms: List<&2, String>, i: Nat, last: Nat, v: Val, out: String, tag: String, outer_rl: List<&2, String>, ch_ls: List<&2, String>, al_opt: Maybe<&2, String>, saved_sp: List<&2, Spare>}
  VjBoxArmEnd{arm_head: String, arms_r: List<&2, String>, i: Nat, last: Nat, v: Val, out: String, tag: String, outer_rl: List<&2, String>, ch_ls: List<&2, String>, al_opt: Maybe<&2, String>, saved_sp: List<&2, Spare>}
  VjUnbox{v: Val, lay: Cb.Lay}
  VjArms{lay: Cb.Lay, sel: String, src: Val, box: Bool}
  VjArmsPack{lay: Cb.Lay}
  VjArmsChain{arms: List<&2, ArmCond>, i: Nat, last: Nat, lay: Cb.Lay, src: Val, t: String, box: Bool, out: List<&2, String>, outer_rl: List<&2, String>, ch_ls: List<&2, String>, al_opt: Maybe<&2, String>, saved_sp: List<&2, Spare>}
  VjArmsArmDone{arm_head: String, idx: Nat, arms_r: List<&2, ArmCond>, last: Nat, lay: Cb.Lay, src: Val, t: String, box: Bool, out: List<&2, String>, outer_rl: List<&2, String>, ch_ls: List<&2, String>, al_opt: Maybe<&2, String>, saved_sp: List<&2, Spare>}

type VRes is Data:
  VRVal{v: Val}
  VRVals{vs: List<&2, Val>}
  VRStr{s: String}

type VjStep is Data:
  VjStep{js: List<&2, Vj>, out: List<&2, VRes>, sc: Sc, ms: EmSt}

def vjs.js(+s: VjStep) -> List<&2, Vj>:
  match s:
    case VjStep{js, out, sc, ms}:
      js

def vjs.out(+s: VjStep) -> List<&2, VRes>:
  match s:
    case VjStep{js, out, sc, ms}:
      out

def vjs.sc(+s: VjStep) -> Sc:
  match s:
    case VjStep{js, out, sc, ms}:
      sc

def vjs.ms(+s: VjStep) -> EmSt:
  match s:
    case VjStep{js, out, sc, ms}:
      ms

def vres.v(xs: List<&2, VRes>) -> Val:
  match xs:
    case Con{VRVal{v}, _}:
      v
    case _:
      val.new(Nil{}, Cb.BOX(), Nil{}, False{})

def vres.vs(xs: List<&2, VRes>) -> List<&2, Val>:
  match xs:
    case Con{VRVals{vs}, _}:
      vs
    case _:
      Nil{}

def vres.s(xs: List<&2, VRes>) -> String:
  match xs:
    case Con{VRStr{s}, _}:
      s
    case _:
      "0"

def vres.tail(xs: List<&2, VRes>) -> List<&2, VRes>:
  List.drop(&2, VRes, xs, 1n)

def vals.rs(vs: List<&2, Val>) -> List<&2, Maybe<&2, String>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, r}:
      List.append(&2, Maybe<&2, String>, val.rs(v), vals.rs(r))

def own.vals.ws(vs: List<&2, Val>, sc: Sc, ms: EmSt, acc: List<&2, String>) -> LsSc:
  match vs:
    case Nil{}:
      LsSc{List.reverse(&2, String, acc), sc, ms}
    case Con{f, r}:
      +or = val.own.ss(f, None{}, False{}, sc, ms)
      own.vals.ws(r, lssc.sc(or), lssc.ms(or), List.append(&2, String, List.reverse(&2, String, lssc.ss(or)), acc))

def assign.outs(out_tail: List<&2, String>, ws: List<&2, String>) -> List<&2, String>:
  match out_tail ws:
    case Con{o, or} Con{w, wr}:
      (o ++ " = " ++ w ++ ";") <> assign.outs(or, wr)
    case _ _:
      Nil{}

def read.arm.vals(box: Bool, sc: Sc, ms: EmSt, +src: Val, +t: String, +k: String) -> VsSc:
  match box:
    case True{}:
      node.fields(sc, ms, t, Ca.list.nth(Maybe<&2, String>, val.rs(src), 0n, None{}), k, False{})
    case False{}:
      VsSc{val.arm(src, k), sc, ms}

def seg.open.arm(+sc: Sc) -> Sc:
  +sg = sc.seg(sc)
  +sg2 = seg.set.tab(seg.set.lines(sg, Nil{}), (seg.tab(sg) + 1 : U32))
  sc.set.spares(sc.set.seg(sc, sg2), Nil{})

def seg.close.arm(+sc: Sc, saved_sp: List<&2, Spare>) -> ArmClose:
  +sg = sc.seg(sc)
  +arm_ls = seg.lines(sg)
  +sg2 = seg.set.tab(seg.set.lines(sg, Nil{}), (seg.tab(sg) - 1 : U32))
  ArmClose{arm_ls, sc.set.spares(sc.set.seg(sc, sg2), saved_sp)}

type CondsM is Data:
  CondsM{cs: List<&2, ArmCond>, ms: EmSt}

def condsm.cs(+c: CondsM) -> List<&2, ArmCond>:
  match c:
    case CondsM{cs, ms}:
      cs

def condsm.ms(+c: CondsM) -> EmSt:
  match c:
    case CondsM{cs, ms}:
      ms

def arm.cond.one(box: Bool, +t: String, +k: String, +i: Nat, +ms: EmSt) -> SM:
  match box:
    case True{}:
      +cr = Ca.cid.mac(k, emst.es(ms))
      SM{"term_aux(" ++ t ++ ") == " ++ Ca.ses.s(cr), emst.set.es(ms, Ca.ses.es(cr))}
    case False{}:
      SM{t ++ " == " ++ Nat.show(i), ms}

def pre.arm.conds(arms: List<&2, String>, +box: Bool, +t: String, +i: Nat, ms: EmSt, acc: List<&2, ArmCond>) -> CondsM:
  match arms:
    case Nil{}:
      CondsM{List.reverse(&2, ArmCond, acc), ms}
    case Con{+k, r}:
      +c1 = arm.cond.one(box, t, k, i, ms)
      pre.arm.conds(r, box, t, (i + 1n : Nat), sm.ms(c1), ArmCond{k, sm.s(c1)} <> acc)

def vj.to.step(eq: Bool, to_box: Bool, from_box: Bool, +v: Val, lay: Cb.Lay, r: List<&2, Vj>, out: List<&2, VRes>, sc: Sc, ms: EmSt) -> VjStep:
  match eq to_box from_box:
    case True{} _ _:
      VjStep{r, VRVal{v} <> out, sc, ms}
    case False{} True{} _:
      VjStep{VjBox{v} <> VjWrapBox{} <> r, out, sc, ms}
    case False{} False{} True{}:
      VjStep{VjUnbox{v, lay} <> r, out, sc, ms}
    case False{} False{} False{}:
      VjStep{VjArms{lay, Ca.list.nth(String, val.ws(v), 0n, "0"), v, False{}} <> r, out, sc, ms}

def vj.box.arms(arms: List<&2, String>, +v: Val, r: List<&2, Vj>, out: List<&2, VRes>, sc: Sc, +ms: EmSt) -> VjStep:
  match arms:
    case Nil{}:
      VjStep{r, VRStr{"0"} <> out, sc, ms}
    case Con{+k0, Nil{}}:
      +nr = Ca.es.node(emst.es(ms), k0)
      +nls = Cb.lay.arm.of(Cb.lay.ar(Ca.layes.l(nr)), k0)
      VjStep{VjToList{val.arm(v, k0), nls, True{}, Nil{}} <> VjBoxDone{k0} <> r, out, sc, emst.set.es(ms, Ca.layes.es(nr))}
    case Con{+k0, Con{+k1, +kr}}:
      +all_arms : List<&2, String> = k0 <> k1 <> kr
      +alen = List.length(&2, String, all_arms)
      +hr = emit.hold(sc, ms, ["0"], "b", Nil{})
      +b_out = Ca.list.nth(String, lssc.ss(hr), 0n, "0")
      +tr = emit.alias(lssc.sc(hr), lssc.ms(hr), Ca.list.nth(String, val.ws(v), 0n, "0"), "t", Nil{})
      +sc2 = ssc.sc(tr)
      +sg = sc.seg(sc2)
      +outer_rl = seg.rev_lines(sg)
      +sc3 = sc.set.seg(sc2, seg.set.lines(sg, Nil{}))
      VjStep{VjBoxChain{all_arms, 0n, Nat.sub(alen, 1n), v, b_out, ssc.s(tr), outer_rl, Nil{}, None{}, sc.spares(sc3)} <> r, out, sc3, ssc.ms(tr)}

def vj.box.step(has_arms: Bool, +v: Val, r: List<&2, Vj>, out: List<&2, VRes>, sc: Sc, ms: EmSt) -> VjStep:
  match has_arms:
    case False{}:
      +or = val.own.ss(v, None{}, False{}, sc, ms)
      VjStep{r, VRStr{Ca.list.nth(String, lssc.ss(or), 0n, "0")} <> out, lssc.sc(or), lssc.ms(or)}
    case True{}:
      vj.box.arms(Cb.arms.names(Cb.lay.ar(val.lay(v))), v, r, out, sc, ms)

def vj.unbox.step(has_arms: Bool, +v: Val, lay: Cb.Lay, r: List<&2, Vj>, out: List<&2, VRes>, sc: Sc, ms: EmSt) -> VjStep:
  match has_arms:
    case False{}:
      VjStep{r, VRVal{val.new(val.ws(v), lay, Nil{}, False{})} <> out, sc, ms}
    case True{}:
      +tr = emit.alias(sc, ms, Ca.list.nth(String, val.ws(v), 0n, "0"), "u", Nil{})
      VjStep{VjArms{lay, ssc.s(tr), v, True{}} <> r, out, ssc.sc(tr), ssc.ms(tr)}

def vj.arms.step(arms: List<&2, String>, +lay: Cb.Lay, +sel: String, src: Val, +box: Bool, r: List<&2, Vj>, out: List<&2, VRes>, sc: Sc, ms: EmSt) -> VjStep:
  match arms:
    case Nil{}:
      VjStep{r, VRVal{val.new(Nil{}, lay, Nil{}, False{})} <> out, sc, ms}
    case Con{+k0, Nil{}}:
      +rv = read.arm.vals(box, sc, ms, src, sel, k0)
      +target_ls = Cb.lay.arm.of(Cb.lay.ar(lay), k0)
      VjStep{VjToList{vssc.vs(rv), target_ls, False{}, Nil{}} <> VjArmsPack{lay} <> r, out, vssc.sc(rv), vssc.ms(rv)}
    case Con{+k0, Con{+k1, +kr}}:
      +all_arms : List<&2, String> = k0 <> k1 <> kr
      +alen = List.length(&2, String, all_arms)
      +ks = Cb.lay.ks(lay)
      +hr = emit.hold(sc, ms, List.replicate(String, List.length(&2, Cb.Ki, ks), "0"), "o", ks)
      +tr = emit.alias(lssc.sc(hr), lssc.ms(hr), sel, "t", Nil{})
      +t = ssc.s(tr)
      +cm = pre.arm.conds(all_arms, box, t, 0n, ssc.ms(tr), Nil{})
      +sc2 = ssc.sc(tr)
      +sg = sc.seg(sc2)
      +outer_rl = seg.rev_lines(sg)
      +sc3 = sc.set.seg(sc2, seg.set.lines(sg, Nil{}))
      VjStep{VjArmsChain{condsm.cs(cm), 0n, Nat.sub(alen, 1n), lay, src, t, box, lssc.ss(hr), outer_rl, Nil{}, None{}, sc.spares(sc3)} <> r, out, sc3, condsm.ms(cm)}

def vj.to1.own(own_each: Bool, +fv: Val, sc: Sc, ms: EmSt) -> EmSt:
  match own_each:
    case True{}:
      lssc.ms(val.own.ss(fv, None{}, False{}, sc, ms))
    case False{}:
      ms

def vj.step(j: Vj, r: List<&2, Vj>, +out: List<&2, VRes>, +sc: Sc, +ms: EmSt) -> VjStep:
  match j:
    case VjTo{+v, +lay}:
      vj.to.step(Cb.lay.eq(val.lay(v), lay), Cb.lay.is_box(lay), Cb.lay.is_box(val.lay(v)), v, lay, r, out, sc, ms)
    case VjWrapBox{}:
      VjStep{r, VRVal{val.new([vres.s(out)], Cb.BOX(), Nil{}, False{})} <> vres.tail(out), sc, ms}
    case VjToList{Nil{}, ls, oe, acc}:
      VjStep{r, VRVals{List.reverse(&2, Val, acc)} <> out, sc, ms}
    case VjToList{vs, Nil{}, oe, acc}:
      VjStep{r, VRVals{List.reverse(&2, Val, acc)} <> out, sc, ms}
    case VjToList{Con{v, vr}, Con{l, lr}, oe, acc}:
      VjStep{VjTo{v, l} <> VjTo1{vr, lr, oe, acc} <> r, out, sc, ms}
    case VjTo1{vr, lr, +oe, acc}:
      +fv = vres.v(out)
      +ms2 = vj.to1.own(oe, fv, sc, ms)
      VjStep{VjToList{vr, lr, oe, fv <> acc} <> r, vres.tail(out), sc, ms2}
    case VjBox{+v}:
      vj.box.step(Cb.lay.am(val.lay(v)), v, r, out, sc, ms)
    case VjBoxDone{k}:
      +fs = vres.vs(out)
      +cb = ctr.build(sc, ms, k, vals.ws(fs), False{})
      VjStep{r, VRStr{ssc.s(cb)} <> vres.tail(out), ssc.sc(cb), ssc.ms(cb)}
    case VjBoxChain{Nil{}, i, last, v, b_out, tag, outer_rl, ch_ls, al_opt, saved_sp}:
      +close = indent(seg.tab(sc.seg(sc))) ++ "}"
      +fin = chain.finish(al_opt, List.append(&2, String, ch_ls, [close]), outer_rl, sc.set.spares(sc, saved_sp), ms)
      VjStep{r, VRStr{b_out} <> out, scm.sc(fin), scm.ms(fin)}
    case VjBoxChain{Con{+k, kr}, +i, +last, +v, b_out, +tag, outer_rl, ch_ls, al_opt, saved_sp}:
      +hd = indent(seg.tab(sc.seg(sc))) ++ chain.head(i, last, tag ++ " == " ++ Nat.show(i))
      +nr = Ca.es.node(emst.es(ms), k)
      +nls = Cb.lay.arm.of(Cb.lay.ar(Ca.layes.l(nr)), k)
      +sc_arm = seg.open.arm(sc)
      VjStep{VjToList{val.arm(v, k), nls, True{}, Nil{}} <> VjBoxDone{k} <> VjBoxArmEnd{hd, kr, i, last, v, b_out, tag, outer_rl, ch_ls, al_opt, saved_sp} <> r, out, sc_arm, emst.set.es(ms, Ca.layes.es(nr))}
    case VjBoxArmEnd{hd, kr, +i, last, v, +b_out, tag, outer_rl, ch_ls, al_opt, +saved_sp}:
      +built = vres.s(out)
      +sc1 = file.push(sc, [b_out ++ " = " ++ built ++ ";"])
      +cl = seg.close.arm(sc1, saved_sp)
      +arm_ls = aclose.ls(cl)
      +al2 = alloc.merge(Nat.is_eq(i, 0n), al_opt, arm.alloc(arm_ls))
      +ch2 = List.append(&2, String, ch_ls, hd <> arm_ls)
      VjStep{VjBoxChain{kr, (i + 1n : Nat), last, v, b_out, tag, outer_rl, ch2, al2, saved_sp} <> r, vres.tail(out), aclose.sc(cl), ms}
    case VjUnbox{+v, +lay}:
      vj.unbox.step(Cb.lay.am(lay), v, lay, r, out, sc, ms)
    case VjArms{+lay, sel, src, box}:
      vj.arms.step(Cb.arms.names(Cb.lay.ar(lay)), lay, sel, src, box, r, out, sc, ms)
    case VjArmsPack{lay}:
      +fs = vres.vs(out)
      VjStep{r, VRVal{val.new(vals.ws(fs), lay, vals.rs(fs), False{})} <> vres.tail(out), sc, ms}
    case VjArmsChain{Nil{}, i, last, lay, src, t, box, out_ws, outer_rl, ch_ls, al_opt, saved_sp}:
      +close = indent(seg.tab(sc.seg(sc))) ++ "}"
      +fin = chain.finish(al_opt, List.append(&2, String, ch_ls, [close]), outer_rl, sc.set.spares(sc, saved_sp), ms)
      VjStep{r, VRVal{val.new(out_ws, lay, Nil{}, False{})} <> out, scm.sc(fin), scm.ms(fin)}
    case VjArmsChain{Con{ArmCond{+k, cond}, kr}, +i, +last, +lay, +src, +t, +box, +out_ws, outer_rl, ch_ls, al_opt, saved_sp}:
      +hd = indent(seg.tab(sc.seg(sc))) ++ chain.head(i, last, cond)
      +sc_arm0 = seg.open.arm(sc)
      +sc_arm1 = file.push(sc_arm0, [Ca.list.nth(String, out_ws, 0n, "0") ++ " = " ++ Nat.show(i) ++ ";"])
      +rv = read.arm.vals(box, sc_arm1, ms, src, t, k)
      +target_ls = Cb.lay.arm.of(Cb.lay.ar(lay), k)
      VjStep{VjToList{vssc.vs(rv), target_ls, False{}, Nil{}} <> VjArmsArmDone{hd, i, kr, last, lay, src, t, box, out_ws, outer_rl, ch_ls, al_opt, saved_sp} <> r, out, vssc.sc(rv), vssc.ms(rv)}
    case VjArmsArmDone{hd, +i, kr, last, lay, src, t, box, +out_ws, outer_rl, ch_ls, al_opt, +saved_sp}:
      +fs = vres.vs(out)
      +or = own.vals.ws(fs, sc, ms, Nil{})
      +sc1 = file.push(lssc.sc(or), assign.outs(List.drop(&2, String, out_ws, 1n), lssc.ss(or)))
      +cl = seg.close.arm(sc1, saved_sp)
      +arm_ls = aclose.ls(cl)
      +al2 = alloc.merge(Nat.is_eq(i, 0n), al_opt, arm.alloc(arm_ls))
      +ch2 = List.append(&2, String, ch_ls, hd <> arm_ls)
      VjStep{VjArmsChain{kr, (i + 1n : Nat), last, lay, src, t, box, out_ws, outer_rl, ch2, al2, saved_sp} <> r, vres.tail(out), aclose.sc(cl), lssc.ms(or)}

def vj.go(fuel: Nat, js: List<&2, Vj>, out: List<&2, VRes>, sc: Sc, ms: EmSt) -> VjStep:
  match fuel js:
    case 0n _:
      VjStep{Nil{}, out, sc, ms}
    case _ Nil{}:
      VjStep{Nil{}, out, sc, ms}
    case 1n+f Con{j, r}:
      +st = vj.step(j, r, out, sc, ms)
      vj.go(f, vjs.js(st), vjs.out(st), vjs.sc(st), vjs.ms(st))

def vj.v(+st: VjStep) -> VSc:
  VSc{vres.v(vjs.out(st)), vjs.sc(st), vjs.ms(st)}

def vj.vs(+st: VjStep) -> VsSc:
  VsSc{vres.vs(vjs.out(st)), vjs.sc(st), vjs.ms(st)}

def vj.s(+st: VjStep) -> SSc:
  SSc{vres.s(vjs.out(st)), vjs.sc(st), vjs.ms(st)}

def val.to(sc: Sc, ms: EmSt, v: Val, lay: Cb.Lay) -> VSc:
  vj.v(vj.go(4294967295n, [VjTo{v, lay}], Nil{}, sc, ms))

def val.to.list(sc: Sc, ms: EmSt, vs: List<&2, Val>, ls: List<&2, Cb.Lay>) -> VsSc:
  vj.vs(vj.go(4294967295n, [VjToList{vs, ls, False{}, Nil{}}], Nil{}, sc, ms))

def val.box(sc: Sc, ms: EmSt, v: Val) -> SSc:
  vj.s(vj.go(4294967295n, [VjBox{v}], Nil{}, sc, ms))

def val.unbox(sc: Sc, ms: EmSt, v: Val, lay: Cb.Lay) -> VSc:
  vj.v(vj.go(4294967295n, [VjUnbox{v, lay}], Nil{}, sc, ms))

# Arrays: arr_cells, arr_new, arr_q, arr_loc, arr_op, arr_leaf (comp.ts L1555-1635)
# ---------------------------------------------------------------------------------

def lay.arr.kind(+el: Cb.Lay) -> U32:
  Bool.pick(U32, Cb.ki.non_w32(Cb.lay.ks(el)), 1, 0)

def lay.arr.lgs(+el: Cb.Lay) -> U32:
  Ca.cls.fit(U32.from_nat(Cb.lay.n(el)))

def subst.dollar(cs: List<&2, U32>, +rep: List<&2, U32>) -> List<&2, U32>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{36, r}:
      List.append(&2, U32, rep, subst.dollar(r, rep))
    case Con{c, r}:
      c <> subst.dollar(r, rep)

def arr.cell.exprs(ks: List<&2, Cb.Ki>, +arr: U32, +l: String, +at: String, +box: String, +j: U32) -> List<&2, String>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{Cb.KB{}, kr}:
      +idx = l ++ " + " ++ at ++ " + " ++ U32.show(j)
      +ex = T.str.cps(subst.dollar(T.cps.of(box), T.cps.of(idx)))
      ex <> arr.cell.exprs(kr, arr, l, at, box, (j + 1 : U32))
    case Con{kd, kr}:
      +ex = "blk_read(e.mem, " ++ U32.show(arr) ++ ", " ++ l ++ ", " ++ at ++ " + " ++ U32.show(j) ++ ")"
      ex <> arr.cell.exprs(kr, arr, l, at, box, (j + 1 : U32))

def arr.cells(sc: Sc, ms: EmSt, l: String, at: String, +el: Cb.Lay, box: String) -> VSc:
  +ks = Cb.lay.ks(el)
  +hr = emit.hold(sc, ms, arr.cell.exprs(ks, lay.arr.kind(el), l, at, box, 0), "c", ks)
  VSc{val.new(lssc.ss(hr), el, Nil{}, False{}), lssc.sc(hr), lssc.ms(hr)}

def fv.assigns(+fv: String, ws: List<&2, String>, +j: U32) -> List<&2, String>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, r}:
      (fv ++ "[" ++ U32.show(j) ++ "] = " ++ w ++ ";") <> fv.assigns(fv, r, (j + 1 : U32))

def arr.new(sc: Sc, ms: EmSt, +d: String, v: Val, +el: Cb.Lay) -> SSc:
  +arr = lay.arr.kind(el)
  +lgs = lay.arr.lgs(el)
  +tr = val.to(sc, ms, v, el)
  +or = val.own.ss(vsc.v(tr), None{}, False{}, vsc.sc(tr), vsc.ms(tr))
  +ws = lssc.ss(or)
  +wlen = U32.from_nat(List.length(&2, String, ws))
  +flen = Bool.pick(U32, U32.is_eq(wlen, 0), 1, wlen)
  +nr = name.local(lssc.sc(or), lssc.ms(or), "fv")
  +fv = ssc.s(nr)
  +sc2 = file.push(ssc.sc(nr), ("Term " ++ fv ++ "[" ++ U32.show(flen) ++ "];") <> fv.assigns(fv, ws, 0))
  +call = "blk_new(e, " ++ U32.show(arr) ++ ", " ++ d ++ ", " ++ U32.show(lgs) ++ ", " ++ U32.show(wlen) ++ ", " ++ fv ++ ")"
  SSc{call, sc2, ssc.ms(nr)}

def arr.q(kd: Cb.Ki, +es: Ca.Es) -> Bool:
  Bool.and(Cb.ki.eq(kd, Cb.KB{}), Ca.fact(es, "type", "Array"))

def index.of.str(xs: List<&2, String>, +target: String, +i: U32) -> Maybe<&2, U32>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, r}:
      Bool.pick(Maybe<&2, U32>, String.eq(x, target), Some{i}, index.of.str(r, target, (i + 1 : U32)))

def p.matches(p_opt: Maybe<&2, U32>, i: U32) -> Bool:
  match p_opt:
    case None{}:
      True{}
    case Some{p}:
      U32.is_eq(p, i)

def arr.loc.go(ks: List<&2, Cb.Ki>, +native: Bool, +es: Ca.Es, +a: String, +p_opt: Maybe<&2, U32>, +i: U32, +s: String) -> String:
  match ks:
    case Nil{}:
      s
    case Con{kd, kr}:
      +ok = Bool.and(native, Bool.and(arr.q(kd, es), p.matches(p_opt, i)))
      +s2 = Bool.pick(String, ok, a ++ " == h" ++ U32.show(i) ++ " ? q" ++ U32.show(i) ++ " : " ++ s, s)
      arr.loc.go(kr, native, es, a, p_opt, (i + 1 : U32), s2)

def arr.loc(+sc: Sc, +ms: EmSt, +a: String) -> String:
  +sg = sc.seg(sc)
  +p_opt = index.of.str(seg.params(sg), a, 0)
  arr.loc.go(seg.ks(sg), seg.native(sg), emst.es(ms), a, p_opt, 0, "blk_loc(e.mem, " ++ a ++ ")")

def blk.writes(ws: List<&2, String>, +arr: U32, +l: String, +at: String, +j: U32) -> List<&2, String>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, r}:
      ("blk_write(e.mem, " ++ U32.show(arr) ++ ", " ++ l ++ ", " ++ at ++ " + " ++ U32.show(j) ++ ", " ++ w ++ ");") <> blk.writes(r, arr, l, at, (j + 1 : U32))

def val.at(vs: List<&2, Val>, i: Nat) -> Val:
  Ca.list.nth(Val, vs, i, val.new(Nil{}, Cb.BOX(), Nil{}, False{}))

def val.w0(v: Val) -> String:
  Ca.list.nth(String, val.ws(v), 0n, "0")

def arr.op.write.end(is_swap: Bool, sc2: Sc, ms2: EmSt, a: String, el: Cb.Lay, +old: Val) -> VSc:
  match is_swap:
    case True{}:
      +tup_lay = Cb.lay.pack([Cb.Arm{"Tuple", [Cb.BOX(), el]}])
      VSc{val.new(a <> val.ws(old), tup_lay, Nil{}, False{}), sc2, ms2}
    case False{}:
      +sc3 = val.sink(sc2, old)
      VSc{val.new([a], Cb.BOX(), Nil{}, False{}), sc3, ms2}

def arr.op.rw(get: Bool, sc: Sc, ms: EmSt, k: String, a: String, l: String, at: String, arr: U32, +el: Cb.Lay, old: Val, arg2: Val) -> VSc:
  match get:
    case True{}:
      +tup_lay = Cb.lay.pack([Cb.Arm{"Tuple", [Cb.BOX(), el]}])
      VSc{val.new(a <> val.ws(old), tup_lay, Nil{}, False{}), sc, ms}
    case False{}:
      +tr = val.to(sc, ms, arg2, el)
      +or = val.own.ss(vsc.v(tr), None{}, False{}, vsc.sc(tr), vsc.ms(tr))
      +sc2 = file.push(lssc.sc(or), blk.writes(lssc.ss(or), arr, l, at, 0))
      arr.op.write.end(String.eq(k, "Array.swap"), sc2, lssc.ms(or), a, el, old)

def arr.op.rest(is_size: Bool, +sc1: Sc, +ms1: EmSt, +k: String, +a: String, arr: U32, +lgs: U32, +el: Cb.Lay, +args: List<&2, Val>) -> VSc:
  match is_size:
    case True{}:
      +tup = Cb.lay.pack([Cb.Arm{"Tuple", [Cb.BOX(), Cb.W32()]}])
      VSc{val.new([a, "(1ull << (blk_cls(" ++ a ++ ") - " ++ U32.show(lgs) ++ "))"], tup, Nil{}, False{}), sc1, ms1}
    case False{}:
      +raw = String.eq(k, "Array.get_unchecked")
      +get = Bool.or(raw, String.eq(k, "Array.get"))
      +i_w = val.w0(val.at(args, 1n))
      +at_ex = Bool.pick(String, raw, "((u32)" ++ i_w ++ " << " ++ U32.show(lgs) ++ ")", "blk_at(" ++ a ++ ", " ++ i_w ++ ", " ++ U32.show(lgs) ++ ")")
      +hr = emit.hold(sc1, ms1, [arr.loc(sc1, ms1, a), at_ex], "at", Nil{})
      +l = Ca.list.nth(String, lssc.ss(hr), 0n, "0")
      +at = Ca.list.nth(String, lssc.ss(hr), 1n, "0")
      +box_t = Bool.pick(String, get, "blk_keep(e, $)", "e.mem[$]")
      +cr = arr.cells(lssc.sc(hr), lssc.ms(hr), l, at, el, box_t)
      arr.op.rw(get, vsc.sc(cr), vsc.ms(cr), k, a, l, at, arr, el, vsc.v(cr), val.at(args, 2n))

def arr.op.k(is_new: Bool, sc: Sc, ms: EmSt, +k: String, +el: Cb.Lay, +args: List<&2, Val>) -> VSc:
  match is_new:
    case True{}:
      +nr = arr.new(sc, ms, val.w0(val.at(args, 0n)), val.at(args, 1n), el)
      VSc{val.new([ssc.s(nr)], Cb.BOX(), Nil{}, False{}), ssc.sc(nr), ssc.ms(nr)}
    case False{}:
      +arr = lay.arr.kind(el)
      +lgs = lay.arr.lgs(el)
      +or = val.own.ss(val.at(args, 0n), None{}, False{}, sc, ms)
      +ar = emit.alias(lssc.sc(or), lssc.ms(or), Ca.list.nth(String, lssc.ss(or), 0n, "0"), "a", Nil{})
      arr.op.rest(String.eq(k, "Array.size"), ssc.sc(ar), ssc.ms(ar), k, ssc.s(ar), arr, lgs, el, args)

def arr.op(sc: Sc, ms: EmSt, +k: String, el: Cb.Lay, args: List<&2, Val>) -> VSc:
  arr.op.k(String.eq(k, "Array.new"), sc, ms, k, el, args)

def arr.leaf(+sc: Sc, +ms: EmSt, +s: String, +el: Cb.Lay) -> VSc:
  +cr = arr.cells(sc, ms, arr.loc(sc, ms, s), "0", el, "blk_shr(" ++ s ++ ") ? blk_keep(e, $) : e.mem[$]")
  VSc{vsc.v(cr), file.push(vsc.sc(cr), ["blk_free(e, " ++ s ++ ");"]), vsc.ms(cr)}

# Bindings: uses list, bind_set, bind_uses, bind_dead, bind_pop, seg_open
# -----------------------------------------------------------------------

def ub.find(us: List<&2, Ub>, +pid: U32) -> Maybe<&2, Bind>:
  match us:
    case Nil{}:
      None{}
    case Con{Ub{p, +id, b}, r}:
      Bool.pick(Maybe<&2, Bind>, U32.is_eq(id, pid), Some{b}, ub.find(r, pid))

def ub.has(us: List<&2, Ub>, +pid: U32) -> Bool:
  Maybe.is_some(&2, Bind, ub.find(us, pid))

def ub.head.eq(us: List<&2, Ub>, pid: U32) -> Bool:
  match us:
    case Con{Ub{p, id, b}, r}:
      U32.is_eq(id, pid)
    case Nil{}:
      False{}

def ub.del.go(us: List<&2, Ub>, hit: Bool, +pid: U32) -> List<&2, Ub>:
  match us hit:
    case Nil{} _:
      Nil{}
    case Con{u, r} True{}:
      r
    case Con{u, +r} False{}:
      u <> ub.del.go(r, ub.head.eq(r, pid), pid)

def ub.del(+us: List<&2, Ub>, +pid: U32) -> List<&2, Ub>:
  ub.del.go(us, ub.head.eq(us, pid), pid)

def ub.put.go(us: List<&2, Ub>, hit: Bool, +p: H.H, +pid: U32, +b: Bind) -> List<&2, Ub>:
  match us hit:
    case Nil{} _:
      [Ub{p, pid, b}]
    case Con{Ub{q, id, ob}, r} True{}:
      Ub{q, id, b} <> r
    case Con{u, +r} False{}:
      u <> ub.put.go(r, ub.head.eq(r, pid), p, pid, b)

def bind.set.alive(alive: Bool, +sc: Sc, p: H.H, +pid: U32, +b: Bind, n: U32) -> Sc:
  match alive:
    case True{}:
      +us = sc.uses(sc)
      sc.set.uses(sc, ub.put.go(us, ub.head.eq(us, pid), p, pid, Bind{bind.val(b), n, bind.A(b)}))
    case False{}:
      val.sink(sc.set.uses(sc, ub.del(sc.uses(sc), pid)), bind.val(b))

def bind.set(sc: Sc, +p: H.H, b: Bind, +n: U32) -> Sc:
  bind.set.alive(U32.is_gt(n, 0), sc, p, Cb.var.i(p), b, n)

def bind.uses(+sc: Sc, +ms: EmSt, +p: H.H, v: Val, +rest: List<&2, H.H>, +A: H.H) -> ScM:
  +pid = Cb.var.i(p)
  +ur = Ca.es.uses(emst.es(ms), rest, pid)
  +n = Ca.ues.u(ur)
  +es1 = Ca.ues.es(ur)
  +es2 = Ca.facts.hot(es1, sc.def(sc), Some{A}, Ca.fact(es1, "open", ""), False{})
  ScM{bind.set(sc, p, Bind{v, n, A}, n), emst.set.es(ms, es2)}

def ub.ps(us: List<&2, Ub>) -> List<&2, H.H>:
  match us:
    case Nil{}:
      Nil{}
    case Con{Ub{p, pid, b}, r}:
      p <> ub.ps(r)

def bind.dead.step(m: Maybe<&2, Bind>, sc: Sc, +ms: EmSt, +p: H.H, rest: List<&2, H.H>) -> ScM:
  match m:
    case None{}:
      ScM{sc, ms}
    case Some{+b}:
      +ur = Ca.es.uses(emst.es(ms), rest, Cb.var.i(p))
      +sc2 = bind.set(sc, p, b, U32.min(bind.n(b), Ca.ues.u(ur)))
      ScM{sc2, emst.set.es(ms, Ca.ues.es(ur))}

def bind.dead.go(ps: List<&2, H.H>, +rest: List<&2, H.H>, +sc: Sc, ms: EmSt) -> ScM:
  match ps:
    case Nil{}:
      ScM{sc, ms}
    case Con{+p, r}:
      +st = bind.dead.step(ub.find(sc.uses(sc), Cb.var.i(p)), sc, ms, p, rest)
      bind.dead.go(r, rest, scm.sc(st), scm.ms(st))

def bind.dead(+sc: Sc, ms: EmSt, rest: List<&2, H.H>) -> ScM:
  bind.dead.go(ub.ps(sc.uses(sc)), rest, sc, ms)

def bind.dead.ps(sc: Sc, ms: EmSt, rest: List<&2, H.H>, ps: List<&2, H.H>) -> ScM:
  bind.dead.go(ps, rest, sc, ms)

# lay_at (comp.ts L751)
def lay.at.open(is_open: Bool, es1: Ca.Es, +ms: EmSt, A: H.H, v: Val) -> LayM:
  match is_open:
    case True{}:
      LayM{val.lay(v), emst.set.es(ms, es1)}
    case False{}:
      +lr = Ca.es.lay(es1, A)
      LayM{Ca.layes.l(lr), emst.set.es(ms, Ca.layes.es(lr))}

def lay.at(+ms: EmSt, A_opt: Maybe<&2, H.H>, v: Val) -> LayM:
  match A_opt:
    case None{}:
      LayM{Cb.BOX(), ms}
    case Some{+A}:
      +or = Ca.es.ty.open(emst.es(ms), A)
      lay.at.open(Ca.bes.z(or), Ca.bes.es(or), ms, A, v)

def stk.slot.idx(m: Maybe<&2, U32>, +at: List<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{+idx}:
      Bool.pick(Maybe<&2, U32>, Nat.is_lt(U32.to_nat(idx), List.length(&2, U32, at)), Some{Ca.list.nth(U32, at, U32.to_nat(idx), 0)}, None{})

def stk.slot(fr: Maybe<&2, Frame>, params: List<&2, String>, w: String) -> Maybe<&2, U32>:
  match fr:
    case Some{Frame{0, at}}:
      stk.slot.idx(index.of.str(params, w, 0), at)
    case _:
      None{}

def stk.prefix(m: Maybe<&2, U32>) -> String:
  match m:
    case Some{s}:
      "STK(" ++ i32.show(s) ++ ") = "
    case None{}:
      ""

def keep.lines(owned: List<&2, String>, +fr: Maybe<&2, Frame>, +params: List<&2, String>) -> List<&2, String>:
  match owned:
    case Nil{}:
      Nil{}
    case Con{+w, r}:
      +pre = stk.prefix(stk.slot(fr, params, w))
      (pre ++ w ++ " = term_keep(e, " ++ w ++ ", 1);") <> keep.lines(r, fr, params)

def at.not.box(at: Maybe<&2, Cb.Lay>) -> Bool:
  match at:
    case None{}:
      True{}
    case Some{l}:
      Bool.not(Cb.lay.is_box(l))

def bind.pop.lazy(lazy: Bool, lay: Cb.Lay, +sc: Sc, +ms: EmSt, p: H.H, +b: Bind) -> VSc:
  match lazy:
    case True{}:
      +bv = bind.val(b)
      +v_brw : Val = Val{val.ws(bv), val.lay(bv), val.stat(bv), [Some{Cb.var.k(p)}]}
      val.unbox(sc, ms, v_brw, lay)
    case False{}:
      +bv = bind.val(b)
      +sg = sc.seg(sc)
      +owned = val.owned(bv)
      +sc2 = file.push(sc, keep.lines(owned, seg.frame(sg), seg.params(sg)))
      +es0 = emst.es(ms)
      +es1 = Bool.pick(Ca.Es, Nat.is_gt(List.length(&2, String, owned), 0n), Ca.facts.hot(es0, sc.def(sc2), Some{bind.A(b)}, True{}, False{}), es0)
      VSc{bv, sc2, emst.set.es(ms, es1)}

def bind.pop.many(last_use: Bool, +sc: Sc, ms: EmSt, +x: H.H, +pid: U32, +b: Bind, at: Maybe<&2, Cb.Lay>) -> VSc:
  match last_use:
    case True{}:
      VSc{bind.val(b), sc.set.uses(sc, ub.del(sc.uses(sc), pid)), ms}
    case False{}:
      +sc1 = bind.set(sc, x, b, (bind.n(b) - 1 : U32))
      +lm = lay.at(ms, Some{bind.A(b)}, bind.val(b))
      +lay = laym.l(lm)
      bind.pop.lazy(Bool.and(at.not.box(at), lay.lazy(bind.val(b), lay)), lay, sc1, laym.ms(lm), x, b)

def bind.pop.found(m: Maybe<&2, Bind>, sc: Sc, ms: EmSt, x: H.H, pid: U32, at: Maybe<&2, Cb.Lay>) -> VSc:
  match m:
    case None{}:
      VSc{val.new(["0"], Cb.BOX(), Nil{}, False{}), sc, ms}
    case Some{+b}:
      bind.pop.many(U32.is_le(bind.n(b), 1), sc, ms, x, pid, b, at)

def bind.pop(+sc: Sc, ms: EmSt, +x: H.H, at: Maybe<&2, Cb.Lay>) -> VSc:
  +pid = Cb.var.i(x)
  bind.pop.found(ub.find(sc.uses(sc), pid), sc, ms, x, pid, at)

# seg_open (comp.ts L1409-1419)
def seg.open.ws(ws: List<&2, String>, sc: Sc, +ms: EmSt, acc: List<&2, String>) -> LsSc:
  match ws:
    case Nil{}:
      LsSc{List.reverse(&2, String, acc), sc, ms}
    case Con{w, r}:
      +orig = Ca.es.local.get(emst.es(ms), w)
      +nr = name.local(sc, ms, orig)
      seg.open.ws(r, ssc.sc(nr), ssc.ms(nr), ssc.s(nr) <> acc)

def seg.open.vals(live: List<&2, Ub>, sc: Sc, ms: EmSt, acc: List<&2, Val>) -> VsSc:
  match live:
    case Nil{}:
      VsSc{List.reverse(&2, Val, acc), sc, ms}
    case Con{Ub{p, pid, b}, r}:
      +bv = bind.val(b)
      +wr = seg.open.ws(val.ws(bv), sc, ms, Nil{})
      +nv = val.new(lssc.ss(wr), val.lay(bv), val.rs(bv), False{})
      seg.open.vals(r, lssc.sc(wr), lssc.ms(wr), nv <> acc)

def seg.open.binds(live: List<&2, Ub>, vals: List<&2, Val>, +rest: List<&2, H.H>, sc: Sc, ms: EmSt) -> ScM:
  match live vals:
    case Con{Ub{p, pid, b}, lr} Con{v, vr}:
      +br = bind.uses(sc, ms, p, v, rest, bind.A(b))
      seg.open.binds(lr, vr, rest, scm.sc(br), scm.ms(br))
    case _ _:
      ScM{sc, ms}

def seg.open(sc: Sc, ms: EmSt, name: String, ret: Cb.Lay, frame: Maybe<&2, Frame>, +live: List<&2, Ub>, res: Val, +rest: List<&2, H.H>) -> ScM:
  +vr = seg.open.vals(live, sc, ms, Nil{})
  +vals = vssc.vs(vr)
  +def_k = sc.def(vssc.sc(vr))
  +sl = emst.alloc.slot(vssc.ms(vr))
  +sr = seg.new(um.u(sl), name, ret, List.append(&2, Val, vals, [res]), frame, um.ms(sl))
  +sc_new : Sc = Sc{segm.seg(sr), Nil{}, Nil{}, rest, def_k}
  seg.open.binds(live, vals, rest, sc_new, segm.ms(sr))

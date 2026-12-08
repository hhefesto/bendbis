import Base
import ./Text.bend as T
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Cb.bend as Cb
import ./Ca.bend as Ca
import ./Em1.bend as E

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Em2: the C emitter's term machine (comp.ts L1983-2645, emit_task ..
# emit_chain), on Em1's segments and values.
#
# Sharing. comp.ts's scopes are objects: `{ ...sc, rest }` shares sc's
# segment, uses and spares, and seg_open makes a new segment with its own.
# Here a scope is a value, so a function hands back the scope it ends in.
# When a body leaves a segment for a new one (seg_open in emit_fork) or
# ends, the segment it leaves is parked in EmSt by its slot, with the
# spares it had then (sc.park); whoever shares that segment reads it back
# by slot (sc.unpark). A unit's segments are its parked ones, by slot.

# Parking
# -------

def ms.ab.set(m: E.EmSt, +slot: U32, sp: List<&2, E.Spare>) -> E.EmSt:
  match m:
    case E.EmSt{es, un0, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      E.EmSt{es, un0, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, Map.set(&2, List<&2, E.Spare>, ab, U32.show(slot), sp)}

def ms.ab.get(+m: E.EmSt, +slot: U32) -> List<&2, E.Spare>:
  match m:
    case E.EmSt{es, un0, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      C.mp.get(List<&2, E.Spare>, Nil{}, ab, U32.show(slot))

def ms.seg.get(+m: E.EmSt, +s: E.Seg) -> E.Seg:
  match m:
    case E.EmSt{es, un0, un, sm, sn, lent, lends, clos, fresh, fn, consts, folds, ab}:
      Maybe.default(&2, E.Seg, C.mp.find(E.Seg, sm, U32.show(E.seg.slot(s))), s)

# a scope leaves its segment: the segment and its spares parked
def sc.park(+sc: E.Sc, +ms: E.EmSt) -> E.EmSt:
  +sg = E.sc.seg(sc)
  ms.ab.set(E.emst.put.seg(ms, sg), E.seg.slot(sg), E.sc.spares(sc))

# a scope that shared `at`'s segment, after a body that began in it ended
# in `fin`: the segment as last written, and the spares it had when left
def sc.unpark.at(same: Bool, +at: E.Sc, +fin: E.Sc, +ms: E.EmSt) -> E.Sc:
  match same:
    case True{}:
      E.sc.set.spares(E.sc.set.seg(at, E.sc.seg(fin)), E.sc.spares(fin))
    case False{}:
      +sg = ms.seg.get(ms, E.sc.seg(at))
      E.sc.set.spares(E.sc.set.seg(at, sg), ms.ab.get(ms, E.seg.slot(sg)))

def sc.unpark(+at: E.Sc, +fin: E.Sc, +ms: E.EmSt) -> E.Sc:
  sc.unpark.at(U32.is_eq(E.seg.slot(E.sc.seg(at)), E.seg.slot(E.sc.seg(fin))), at, fin, ms)

# Blocks
# ------

def sc.tab.add(+sc: E.Sc, up: Bool) -> E.Sc:
  match up:
    case True{}:
      +sg = E.sc.seg(sc)
      E.sc.set.seg(sc, E.seg.set.tab(sg, (E.seg.tab(sg) + 1 : U32)))
    case False{}:
      +sg = E.sc.seg(sc)
      E.sc.set.seg(sc, E.seg.set.tab(sg, (E.seg.tab(sg) - 1 : U32)))

# block's opening: the line, then one tab in
def block.open(+sc: E.Sc, +line: String) -> E.Sc:
  sc.tab.add(E.file.push(sc, [line]), True{})

# block's closing: one tab out, then "}"
def block.close(+sc: E.Sc) -> E.Sc:
  E.file.push(sc.tab.add(sc, False{}), ["}"])

# Words
# -----

def r.assigns(xs: List<&2, String>, +i: U32) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      ("r" ++ U32.show(i) ++ " = " ++ x ++ ";") <> r.assigns(r, (i + 1 : U32))

def p.assigns(ps: List<&2, String>, +i: U32) -> List<&2, String>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, r}:
      (p ++ " = r" ++ U32.show(i) ++ ";") <> p.assigns(r, (i + 1 : U32))

def ms.fid(+ms: E.EmSt, +k: String) -> E.SM:
  +r = Ca.seg.fid(k, E.emst.es(ms))
  E.SM{Ca.ses.s(r), E.emst.set.es(ms, Ca.ses.es(r))}

# emit_task
# ---------

def emit.task(+sc: E.Sc, +ms: E.EmSt, +fid: String, +rem: U32, words: List<&2, String>, +cont: String, +idx: String) -> E.SSc:
  E.node.fill(E.seg.ref(sc, fid), ms, "t", "task_node(e, " ++ fid ++ ", " ++ cont ++ ", " ++ idx ++ ", " ++ U32.show(rem) ++ ")", words, False{})

# emit_jump
# ---------

def jump.pre(z: Bool, +bang: Bool, +sc: E.Sc, +ms: E.EmSt, +fid: String, args: List<&2, String>) -> E.ScM:
  match z:
    case False{}:
      E.ScM{sc, ms}
    case True{}:
      +open = Bool.pick(String, bang, "if (!seq) {", "if (!DEVICE && !seq && fid_nofk(" ++ fid ++ ")) {")
      +t = emit.task(block.open(sc, open), ms, fid, 0, args, "WL_CONT", "WL_IDX")
      +sc2 = E.file.push(E.ssc.sc(t), ["return term_tsk(" ++ fid ++ ", " ++ E.ssc.s(t) ++ ");"])
      E.ScM{block.close(sc2), E.ssc.ms(t)}

def jump.fin(other: Bool, +sc: E.Sc, +fid: String) -> E.Sc:
  match other:
    case True{}:
      E.file.push(E.seg.ref(sc, fid), ["WL_JMP(" ++ fid ++ ");"])
    case False{}:
      +sg = E.seg.set.spin(E.sc.seg(sc), True{})
      +sc2 = E.sc.set.seg(sc, sg)
      E.file.push(sc2, List.append(&2, String, p.assigns(E.seg.params(sg), 0), ["WL_AGAIN(" ++ E.seg.fid.of(sg) ++ ");"]))

def emit.jump(+sc: E.Sc, +ms: E.EmSt, +args: List<&2, String>, +k: String, +bang: Bool) -> E.ScM:
  +fr = ms.fid(ms, k)
  +fid = E.sm.s(fr)
  +sc1 = E.sc.set.seg(sc, E.seg.or.fork(E.sc.seg(sc), bang))
  +other = Bool.not(String.eq(E.seg.def(E.sc.seg(sc1)), k))
  +pr = jump.pre(Bool.or(bang, other), bang, sc1, E.sm.ms(fr), fid, args)
  +sc3 = E.file.push(E.scm.sc(pr), r.assigns(args, 0))
  E.ScM{jump.fin(other, sc3, fid), E.scm.ms(pr)}

# emit_put
# --------

def put.dst(xs: List<&2, String>, +ds: Maybe<&2, List<&2, String>>, +j: U32) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{w, r}:
      +d = Maybe.default(&2, String, Maybe.bind(&2, List<&2, String>, String, ds, l => List.get(&2, String, l, U32.to_nat(j))), "r" ++ U32.show(j))
      (d ++ " = " ++ w ++ ";") <> put.dst(r, ds, (j + 1 : U32))

def dst.lay(+dst: Maybe<&2, E.Val>, +sc: E.Sc) -> Cb.Lay:
  match dst:
    case Some{v}:
      E.val.lay(v)
    case None{}:
      E.seg.ret(E.sc.seg(sc))

def dst.ws(+dst: Maybe<&2, E.Val>) -> Maybe<&2, List<&2, String>>:
  match dst:
    case Some{v}:
      Some{E.val.ws(v)}
    case None{}:
      None{}

def emit.put(+sc: E.Sc, +ms: E.EmSt, +dst: Maybe<&2, E.Val>, v: E.Val) -> E.ScM:
  +bd = E.bind.dead(sc, ms, Nil{})
  +none = Maybe.is_none(&2, E.Val, dst)
  +sc1 = Bool.pick(E.Sc, none, E.spare.flush(E.scm.sc(bd)), E.scm.sc(bd))
  +vt = E.val.to(sc1, E.scm.ms(bd), v, dst.lay(dst, sc1))
  +ow = E.val.own.ss(E.vsc.v(vt), None{}, False{}, E.vsc.sc(vt), E.vsc.ms(vt))
  +ws = E.lssc.ss(ow)
  +sc2 = E.file.push(E.lssc.sc(ow), put.dst(ws, dst.ws(dst), 0))
  +sc3 = Bool.pick(E.Sc, none, E.file.push(sc2, ["WL_RETN(" ++ Nat.show(List.length(&2, String, ws)) ++ ");"]), sc2)
  E.ScM{sc3, E.lssc.ms(ow)}

# emit_zero
# ---------

def zeros(ks: List<&2, Cb.Ki>) -> List<&2, String>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, r}:
      "0ull" <> zeros(r)

def emit.zero(+ms: E.EmSt, ty: Maybe<&2, H.H>) -> E.LayM:
  +lr = Ca.es.lay.m(E.emst.es(ms), ty)
  +lay = Ca.layes.l(lr)
  E.LayM{lay, E.emst.set.es(ms, Ca.layes.es(lr))}

def zero.val(+lay: Cb.Lay) -> E.Val:
  E.val.new(zeros(Cb.lay.ks(lay)), lay, Nil{}, False{})

# Fold
# ----
# emit_fold, emit_fold_args, emit_unfold (comp.ts L2204-2285): one job
# machine (they recurse through each other and through term_any). A fold's
# answer: none (null), the term itself (comp.ts's `r === s`), or a new term.

type Fo is Data:
  FoNull{}
  FoSame{}
  FoNew{h: H.H}

def fo.fld(o: Fo) -> E.Fld:
  match o:
    case FoNull{}:
      E.FldNull{}
    case FoSame{}:
      E.FldSame{}
    case FoNew{h}:
      E.FldHit{h}

def fld.fo(f: E.Fld) -> Fo:
  match f:
    case E.FldNull{}:
      FoNull{}
    case E.FldHit{h}:
      FoNew{h}
    case _:
      FoSame{}

def fo.is.null(+o: Fo) -> Bool:
  match o:
    case FoNull{}:
      True{}
    case _:
      False{}

# FL.folds is keyed by the stripped term's object; here by its shape
def fold.key(t: H.H) -> String:
  Cb.same.key(t, 536870912)

# the fold machine's values and jobs
type FdV is Data:
  FvO{o: Fo}
  FvZ{z: Bool}
  FvL{xs: List<&2, H.H>, ch: Bool}

type FdJ is Data:
  FdGo{t: H.H}
  FdMemo{t: H.H, key: String, set: Bool}
  FdUnf{sp: Cb.Sp}
  FdUnfFs{sp: Cb.Sp, h: H.H, T: H.H}
  FdUnfScan{}
  FdScan{ts: List<&2, H.H>}
  FdScanAfter{s: H.H, ts: List<&2, H.H>}
  FdScanRes{b: H.H}
  FdArgs{xs: List<&2, H.H>, lv: List<&2, Bool>, acc: List<&2, H.H>, ch: Bool}
  FdArgPop{a: H.H, xs: List<&2, H.H>, lv: List<&2, Bool>, acc: List<&2, H.H>, ch: Bool}
  FdArgsApp{f: H.H}

type FdS is Data:
  FdS{js: List<&2, FdJ>, vs: List<&2, FdV>, ms: E.EmSt}

def fdv.o(+v: List<&2, FdV>) -> Fo:
  match v:
    case Con{FvO{o}, r}:
      o
    case _:
      FoNull{}

def fdv.z(+v: List<&2, FdV>) -> Bool:
  match v:
    case Con{FvZ{z}, r}:
      z
    case _:
      False{}

def fdv.tail(v: List<&2, FdV>) -> List<&2, FdV>:
  match v:
    case Con{x, r}:
      r
    case Nil{}:
      Nil{}

def ms.es.set(+ms: E.EmSt, es: Ca.Es) -> E.EmSt:
  E.emst.set.es(ms, es)

def ms.bk(+ms: E.EmSt) -> Cb.Bk:
  Ca.es.bk(E.emst.es(ms))

type KM is Data:
  KM{ts: List<&2, H.H>, ms: E.EmSt}

def km.ts(+r: KM) -> List<&2, H.H>:
  match r:
    case KM{ts, ms}:
      ts

def km.ms(+r: KM) -> E.EmSt:
  match r:
    case KM{ts, ms}:
      ms

type HM is Data:
  HM{h: H.H, ms: E.EmSt}

def hm.h(+r: HM) -> H.H:
  match r:
    case HM{h, ms}:
      h

def hm.ms(+r: HM) -> E.EmSt:
  match r:
    case HM{h, ms}:
      ms

# term_kids, on EmSt
def ms.kids(+ms: E.EmSt, s: H.H) -> KM:
  +es = E.emst.es(ms)
  +r = Cb.kids.of(Ca.es.bk(es), s, Ca.es.st(es))
  KM{Cb.kd.ts(r), E.emst.set.es(ms, Ca.es.st.set(es, Cb.kd.st(r)))}

def is.app.ref(t: H.H) -> Bool:
  match t:
    case H.HApp{f, x, s}:
      True{}
    case H.HRef{k, s, b}:
      True{}
    case _:
      False{}

def is.ref(t: H.H) -> Bool:
  match t:
    case H.HRef{k, s, b}:
      True{}
    case _:
      False{}

def ref.k(t: H.H) -> String:
  match t:
    case H.HRef{k, s, b}:
      k
    case _:
      ""

def is.var(t: H.H) -> Bool:
  match t:
    case H.HVar{k, i, s}:
      True{}
    case _:
      False{}

def is.ctr(t: H.H) -> Bool:
  match t:
    case H.HCtr{k, x, s}:
      True{}
    case _:
      False{}

# mat_head
def mat.head(t: H.H) -> Bool:
  match t:
    case H.HMat{k, h, m, s}:
      True{}
    case H.HEfq{s}:
      True{}
    case _:
      False{}

def td.T(t: W.Td) -> H.H:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      T
    case W.TdAdt{n, g, T, c, b}:
      T
    case _:
      H.HEfq{C.NoSp{}}

def app.all.go(xs: List<&2, H.H>, f: H.H) -> H.H:
  match xs:
    case Nil{}:
      f
    case Con{x, r}:
      app.all.go(r, H.HApp{f, x, C.NoSp{}})

def app.all(f: H.H, xs: List<&2, H.H>) -> H.H:
  app.all.go(xs, f)

# emit_unfold's lets: per argument, its probe and value, or none
type Ul is Data:
  Ul{p: H.H, v: H.H}

type UlR is Data:
  UlR{ls: List<&2, Maybe<&2, Ul>>, xs: List<&2, H.H>, hit: Bool, ms: E.EmSt}

def ulr.ls(+r: UlR) -> List<&2, Maybe<&2, Ul>>:
  match r:
    case UlR{ls, xs, hit, ms}:
      ls

def ulr.xs(+r: UlR) -> List<&2, H.H>:
  match r:
    case UlR{ls, xs, hit, ms}:
      xs

def ulr.ms(+r: UlR) -> E.EmSt:
  match r:
    case UlR{ls, xs, hit, ms}:
      ms

# per argument: no let (dead, constant or a variable)
def ul.flags(fs: List<&2, H.H>, lv: List<&2, Bool>) -> List<&2, Bool>:
  match fs lv:
    case Con{+a, fr} Con{l, lr}:
      Bool.or(Bool.or(Bool.not(l), Cb.cf.const(a)), is.var(Cb.cf.strip(a))) <> ul.flags(fr, lr)
    case _ _:
      Nil{}

def ul.go(fs: List<&2, H.H>, zs: List<&2, Bool>, ds: List<&2, Cb.Dom>, +ls: List<&2, Maybe<&2, Ul>>, +xs: List<&2, H.H>, +ms: E.EmSt) -> UlR:
  match fs zs ds:
    case Con{a, fr} Con{True{}, zr} Con{d, dr}:
      ul.go(fr, zr, dr, None{} <> ls, a <> xs, ms)
    case Con{a, fr} Con{False{}, zr} Con{Cb.Dom{q, k, A}, dr}:
      +pr = Ca.es.probe("a", E.emst.es(ms))
      +p = Ca.hes.h(pr)
      ul.go(fr, zr, dr, Some{Ul{p, H.HAnn{a, A, C.NoSp{}}}} <> ls, p <> xs, E.emst.set.es(ms, Ca.hes.es(pr)))
    case _ _ _:
      UlR{List.reverse(&2, Maybe<&2, Ul>, ls), List.reverse(&2, H.H, xs), False{}, ms}

# hit's start: every live argument constant
def ul.hit(fs: List<&2, H.H>, lv: List<&2, Bool>) -> Bool:
  match fs lv:
    case Con{+a, fr} Con{l, lr}:
      Bool.and(Bool.or(Bool.not(l), Cb.cf.const(a)), ul.hit(fr, lr))
    case _ _:
      True{}

# emit_unfold's walk into the body: a lambda takes the next argument, a
# match on a constant constructor takes its arm (and the fields), anything
# else gives up
type Uw is Data:
  UwGo{xs: List<&2, H.H>, b: H.H, hit: Bool}
  UwOk{b: H.H, hit: Bool}
  UwNo{}

def unf.arm(m: Maybe<&2, H.H>, +end: H.H, fs: List<&2, H.H>, +x: H.H, +r: List<&2, H.H>) -> Uw:
  match m:
    case Some{h}:
      UwGo{List.append(&2, H.H, fs, r), h, True{}}
    case None{}:
      UwGo{x <> r, end, True{}}

def unf.ctr(ok: Bool, +bk: Cb.Bk, +k: String, +cx: List<&2, H.H>, w: H.H, +x: H.H, +r: List<&2, H.H>) -> Uw:
  match ok:
    case False{}:
      UwNo{}
    case True{}:
      +mas = Ca.mat.arms(w)
      unf.arm(Ca.ma.find(Ca.mas.arms(mas), k), Ca.mas.end(mas), Cb.ctr.flds(bk, k, cx), x, r)

def unf.mat(c: H.H, +bk: Cb.Bk, w: H.H, +x: H.H, +r: List<&2, H.H>) -> Uw:
  match c:
    case H.HCtr{+k, +cx, s}:
      unf.ctr(Cb.cf.const(H.HCtr{k, cx, s}), bk, k, cx, w, x, r)
    case _:
      UwNo{}

def unf.at(xs: List<&2, H.H>, w: H.H, +b: H.H, +hit: Bool, +bk: Cb.Bk) -> Uw:
  match xs w:
    case Nil{} _:
      UwOk{b, hit}
    case Con{x, r} H.HLam{k, i, cl, s, q}:
      UwGo{r, Ca.term.apply1(Cb.bk.real(bk), H.HLam{k, i, cl, s, q}, x), hit}
    case Con{+x, r} H.HMat{k, h, m, s}:
      unf.mat(Cb.cf.strip(x), bk, H.HMat{k, h, m, s}, x, r)
    case _ _:
      UwNo{}

def unf.next(u: Uw, +bk: Cb.Bk) -> Uw:
  match u:
    case UwGo{xs, +b, hit}:
      unf.at(xs, Cb.cf.strip(b), b, hit, bk)
    case u2:
      u2

def unf.walk(fuel: Nat, u: Uw, +bk: Cb.Bk) -> Uw:
  match fuel u:
    case 0n _:
      UwNo{}
    case 1n+f UwGo{xs, b, hit}:
      unf.walk(f, unf.next(UwGo{xs, b, hit}, bk), bk)
    case _ u2:
      u2

# emit_unfold's `bad`: a lambda or match in the body, or a let's probe
# whose value has one
type Bd is Data:
  BdGo{ts: List<&2, H.H>, ms: E.EmSt}
  BdEnd{z: Bool, ms: E.EmSt}

def ul.find(ls: List<&2, Maybe<&2, Ul>>, +i: U32) -> Maybe<&2, H.H>:
  match ls:
    case Nil{}:
      None{}
    case Con{Some{Ul{p, v}}, r}:
      Bool.pick(Maybe<&2, H.H>, U32.is_eq(Cb.var.i(p), i), Some{v}, ul.find(r, i))
    case Con{None{}, r}:
      ul.find(r, i)

def bd.var(m: Maybe<&2, H.H>, r: List<&2, H.H>, +ms: E.EmSt) -> Bd:
  match m:
    case Some{v}:
      BdGo{v <> r, ms}
    case None{}:
      BdGo{r, ms}

def bd.at(s: H.H, r: List<&2, H.H>, +ls: List<&2, Maybe<&2, Ul>>, +ms: E.EmSt) -> Bd:
  match s:
    case H.HLam{k, i, cl, sp, q}:
      BdEnd{True{}, ms}
    case H.HMat{k, h, m, sp}:
      BdEnd{True{}, ms}
    case H.HEfq{sp}:
      BdEnd{True{}, ms}
    case H.HVar{k, i, sp}:
      bd.var(ul.find(ls, i), r, ms)
    case s2:
      +kr = ms.kids(ms, s2)
      BdGo{List.append(&2, H.H, km.ts(kr), r), km.ms(kr)}

def bd.next(b: Bd, +ls: List<&2, Maybe<&2, Ul>>) -> Bd:
  match b:
    case BdGo{Con{t, r}, ms}:
      bd.at(Cb.cf.force(t), r, ls, ms)
    case BdGo{Nil{}, ms}:
      BdEnd{False{}, ms}
    case b2:
      b2

def bd.go(fuel: Nat, b: Bd, +ls: List<&2, Maybe<&2, Ul>>) -> Bd:
  match fuel b:
    case 0n _:
      b
    case 1n+f BdGo{ts, ms}:
      bd.go(f, bd.next(BdGo{ts, ms}, ls), ls)
    case _ b2:
      b2

def bd.z(+b: Bd) -> Bool:
  match b:
    case BdEnd{z, ms}:
      z
    case BdGo{ts, ms}:
      False{}

def bd.ms(+b: Bd) -> E.EmSt:
  match b:
    case BdEnd{z, ms}:
      ms
    case BdGo{ts, ms}:
      ms

# the lets around the body, the last innermost
def ul.wrap(ls: List<&2, Maybe<&2, Ul>>, b: H.H, +ms: E.EmSt) -> HM:
  match ls:
    case Nil{}:
      HM{b, ms}
    case Con{None{}, r}:
      ul.wrap(r, b, ms)
    case Con{Some{Ul{p, v}}, r}:
      +hr = Ca.es.let.open(E.emst.es(ms), [p], [v], b, [C.QM{}])
      ul.wrap(r, Ca.hes.h(hr), E.emst.set.es(ms, Ca.hes.es(hr)))

type FoM is Data:
  FoM{o: Fo, ms: E.EmSt}

def fom.o(+r: FoM) -> Fo:
  match r:
    case FoM{o, ms}:
      o

def fom.ms(+r: FoM) -> E.EmSt:
  match r:
    case FoM{o, ms}:
      ms

def unf.fin.bad(bad: Bool, b: H.H, ls: List<&2, Maybe<&2, Ul>>, +ms: E.EmSt) -> FoM:
  match bad:
    case True{}:
      FoM{FoNull{}, ms}
    case False{}:
      # the unfolded body is new objects in comp.ts, each binder opened
      # once (term_open's memo): its untagged binders get their tags here
      +tr = Ca.es.tag1(E.emst.es(ms), b)
      +wr = ul.wrap(List.reverse(&2, Maybe<&2, Ul>, ls), Ca.hes.h(tr), E.emst.set.es(ms, Ca.hes.es(tr)))
      FoM{FoNew{hm.h(wr)}, hm.ms(wr)}

def unf.fin(u: Uw, +ls: List<&2, Maybe<&2, Ul>>, +ms: E.EmSt) -> FoM:
  match u:
    case UwOk{+b, True{}}:
      +bd = bd.go(4294967295n, BdGo{[b], ms}, ls)
      unf.fin.bad(bd.z(bd), b, ls, bd.ms(bd))
    case _:
      FoM{FoNull{}, ms}

# the machine
# -----------

def fdv.l(+v: List<&2, FdV>) -> List<&2, H.H>:
  match v:
    case Con{FvL{xs, ch}, r}:
      xs
    case _:
      Nil{}

def fdv.ch(+v: List<&2, FdV>) -> Bool:
  match v:
    case Con{FvL{xs, ch}, r}:
      ch
    case _:
      False{}

# a fold's answer for the term t it was asked of: the term itself, none,
# or the new term under t's annotation
def fd.ann(m: Maybe<&2, H.H>, h: H.H) -> Fo:
  match m:
    case None{}:
      FoNew{h}
    case Some{T}:
      FoNew{H.HAnn{h, T, C.NoSp{}}}

def fd.conv(r: Fo, t: H.H) -> Fo:
  match r:
    case FoNew{h}:
      fd.ann(Cb.ty.ann(t), h)
    case r2:
      r2

# the memo by a term's key, none for a key that names no one term
def fold.get(+ms: E.EmSt, +key: String) -> Maybe<&2, E.Fld>:
  Bool.pick(Maybe<&2, E.Fld>, Cb.same.key.bad(key), None{}, E.emst.fold.get(ms, key))

def fd.memo(set: Bool, +key: String, +r: Fo, +ms: E.EmSt) -> E.EmSt:
  match set:
    case True{}:
      E.emst.fold.set(ms, key, fo.fld(r))
    case False{}:
      ms

def fd.del(z: Bool, +key: String, +ms: E.EmSt) -> E.EmSt:
  match z:
    case True{}:
      E.emst.fold.del(ms, key)
    case False{}:
      ms

def fd.sp(intr: Bool, +sp: Cb.Sp, +t: H.H, +key: String, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match intr:
    case False{}:
      FdS{FdUnf{sp} <> FdUnfScan{} <> FdMemo{t, key, True{}} <> js, vs, ms}
    case True{}:
      FdS{FdArgs{Cb.sp.all(sp), Cb.sp.live(sp), Nil{}, False{}} <> FdArgsApp{Cb.sp.t(sp)} <> FdMemo{t, key, True{}} <> js, vs, ms}

def intr.some(i: Ca.Intr) -> Bool:
  match i:
    case Ca.IntrNo{}:
      False{}
    case _:
      True{}

def intr.has(+bk: Cb.Bk, h: H.H) -> Bool:
  match h:
    case H.HRef{+k, s, b}:
      intr.some(Ca.intr.c(bk, k))
    case _:
      False{}

def fd.miss(c: Bool, +t: H.H, +s: H.H, +key: String, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match c:
    case True{}:
      FdS{FdMemo{t, key, True{}} <> js, FvO{FoSame{}} <> vs, ms}
    case False{}:
      +r = Ca.es.spine(E.emst.es(ms), s)
      +sp = Ca.spes.sp(r)
      fd.sp(intr.has(ms.bk(ms), Cb.sp.t(sp)), sp, t, key, js, vs, E.emst.set.es(ms, Ca.spes.es(r)))

def fd.hit(m: Maybe<&2, E.Fld>, +t: H.H, +s: H.H, +key: String, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match m:
    case Some{f}:
      FdS{FdMemo{t, key, False{}} <> js, FvO{fld.fo(f)} <> vs, ms}
    case None{}:
      fd.miss(Cb.cf.const(s), t, s, key, js, vs, ms)

# emit_unfold's head: a def with a body, called on all its parameters,
# flat
def fd.unf.flat(ok: Bool, +sp: Cb.Sp, +h: H.H, +k: String, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match ok:
    case False{}:
      FdS{js, FvO{FoNull{}} <> vs, ms}
    case True{}:
      +T = td.T(Cb.bk.td(ms.bk(ms), k))
      FdS{FdArgs{Cb.sp.all(sp), Cb.sp.live(sp), Nil{}, False{}} <> FdUnfFs{sp, h, T} <> js, vs, ms}

def fd.unf.n(ok: Bool, +sp: Cb.Sp, +h: H.H, +k: String, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match ok:
    case False{}:
      FdS{js, FvO{FoNull{}} <> vs, ms}
    case True{}:
      +fr = Ca.flat.of(E.emst.es(ms), k)
      fd.unf.flat(Ca.bes.z(fr), sp, h, k, js, vs, E.emst.set.es(ms, Ca.bes.es(fr)))

def fd.unf.h(m: Maybe<&2, H.H>, +n: U32, +sp: Cb.Sp, +k: String, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match m:
    case None{}:
      FdS{js, FvO{FoNull{}} <> vs, ms}
    case Some{h}:
      fd.unf.n(Nat.is_eq(List.length(&2, H.H, Cb.sp.all(sp)), U32.to_nat(n)), sp, h, k, js, vs, ms)

def fd.unf(ref: Bool, +sp: Cb.Sp, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match ref:
    case False{}:
      FdS{js, FvO{FoNull{}} <> vs, ms}
    case True{}:
      +k = ref.k(Cb.sp.t(sp))
      +fr = Ca.es.fun(E.emst.es(ms), k)
      +f = Ca.fnes.f(fr)
      fd.unf.h(Cb.fn.ho(f), Cb.fn.n(f), sp, k, js, vs, E.emst.set.es(ms, Ca.fnes.es(fr)))

def fd.unf.fs(+sp: Cb.Sp, +h: H.H, +T: H.H, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  +fs = fdv.l(vs)
  +lv = Cb.sp.live(sp)
  +bk = ms.bk(ms)
  +ds = Cb.tu.doms(Cb.tele.unbind(Cb.bk.w(bk), T))
  +ur = ul.go(fs, ul.flags(fs, lv), ds, Nil{}, Nil{}, ms)
  +u = unf.walk(4294967295n, UwGo{ulr.xs(ur), h, ul.hit(fs, lv)}, bk)
  +fr = unf.fin(u, ulr.ls(ur), ulr.ms(ur))
  FdS{js, FvO{fom.o(fr)} <> fdv.tail(vs), fom.ms(fr)}

def fd.scan.res(+v: List<&2, FdV>, +b: H.H) -> Fo:
  Bool.pick(Fo, fdv.z(v), FoNull{}, FoNew{b})

def fd.unf.scan(r: Fo, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match r:
    case FoNew{+b}:
      FdS{FdScan{[b]} <> FdScanRes{b} <> js, vs, ms}
    case _:
      FdS{js, FvO{FoNull{}} <> vs, ms}

def fd.scan.at(app: Bool, neg: Bool, +s: H.H, +r: List<&2, H.H>, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match app neg:
    case True{} _:
      FdS{FdGo{s} <> FdScanAfter{s, r} <> js, vs, ms}
    case False{} True{}:
      FdS{js, FvZ{True{}} <> vs, ms}
    case False{} False{}:
      +kr = ms.kids(ms, s)
      FdS{FdScan{List.append(&2, H.H, km.ts(kr), r)} <> js, vs, km.ms(kr)}

def fd.scan.after(neg: Bool, +s: H.H, +r: List<&2, H.H>, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match neg:
    case True{}:
      FdS{js, FvZ{True{}} <> vs, ms}
    case False{}:
      +kr = ms.kids(ms, s)
      FdS{FdScan{List.append(&2, H.H, km.ts(kr), r)} <> js, vs, km.ms(kr)}

def fd.arg.pop(r: Fo, +a: H.H, xr: List<&2, H.H>, lr: List<&2, Bool>, acc: List<&2, H.H>, ch: Bool) -> FdJ:
  match r:
    case FoNew{h}:
      FdArgs{xr, lr, h <> acc, True{}}
    case _:
      FdArgs{xr, lr, a <> acc, ch}

def fd.args.app(ch: Bool, f: H.H, xs: List<&2, H.H>) -> Fo:
  match ch:
    case True{}:
      FoNew{app.all(f, xs)}
    case False{}:
      FoSame{}

def fd.step(j: FdJ, js: List<&2, FdJ>, +vs: List<&2, FdV>, +ms: E.EmSt) -> FdS:
  match j:
    case FdGo{+t}:
      +s = Cb.cf.strip(t)
      +key = fold.key(s)
      fd.hit(fold.get(ms, key), t, s, key, js, vs, ms)
    case FdMemo{+t, +key, set}:
      +r = fdv.o(vs)
      +ms1 = fd.memo(Bool.and(set, Bool.not(Cb.same.key.bad(key))), key, r, ms)
      +ms2 = fd.del(Bool.and(fo.is.null(r), E.emst.fuel.neg(ms1)), key, ms1)
      FdS{js, FvO{fd.conv(r, t)} <> fdv.tail(vs), ms2}
    case FdUnf{+sp}:
      fd.unf(is.ref(Cb.sp.t(sp)), sp, js, vs, ms)
    case FdUnfFs{sp, h, T}:
      fd.unf.fs(sp, h, T, js, vs, ms)
    case FdUnfScan{}:
      fd.unf.scan(fdv.o(vs), js, fdv.tail(vs), ms)
    case FdScan{Nil{}}:
      FdS{js, FvZ{False{}} <> vs, ms}
    case FdScan{Con{t, r}}:
      +s = Cb.cf.force(t)
      +bm = E.emst.fuel.dec(ms)
      fd.scan.at(is.app.ref(s), E.bm.z(bm), s, r, js, vs, E.bm.ms(bm))
    case FdScanAfter{s, r}:
      fd.scan.after(E.emst.fuel.neg(ms), s, r, js, fdv.tail(vs), ms)
    case FdScanRes{b}:
      FdS{js, FvO{fd.scan.res(vs, b)} <> fdv.tail(vs), ms}
    case FdArgs{Con{+x, xr}, Con{True{}, lr}, acc, ch}:
      FdS{FdGo{x} <> FdArgPop{x, xr, lr, acc, ch} <> js, vs, ms}
    case FdArgs{Con{x, xr}, Con{False{}, lr}, acc, ch}:
      FdS{FdArgs{xr, lr, x <> acc, ch} <> js, vs, ms}
    case FdArgs{xs, lv, acc, ch}:
      FdS{js, FvL{List.reverse(&2, H.H, acc), ch} <> vs, ms}
    case FdArgPop{a, xr, lr, acc, ch}:
      FdS{fd.arg.pop(fdv.o(vs), a, xr, lr, acc, ch) <> js, fdv.tail(vs), ms}
    case FdArgsApp{f}:
      FdS{js, FvO{fd.args.app(fdv.ch(vs), f, fdv.l(vs))} <> fdv.tail(vs), ms}

def fd.go(fuel: Nat, s: FdS) -> FdS:
  match fuel s:
    case 0n _:
      s
    case _ FdS{Nil{}, vs, ms}:
      FdS{Nil{}, vs, ms}
    case 1n+f FdS{Con{j, js}, vs, ms}:
      fd.go(f, fd.step(j, js, vs, ms))

def fds.vs(+s: FdS) -> List<&2, FdV>:
  match s:
    case FdS{js, vs, ms}:
      vs

def fds.ms(+s: FdS) -> E.EmSt:
  match s:
    case FdS{js, vs, ms}:
      ms

# emit_fold(sc, t)
def emit.fold(+ms: E.EmSt, t: H.H) -> FoM:
  +s = fd.go(4294967295n, FdS{[FdGo{t}], Nil{}, ms})
  FoM{fdv.o(fds.vs(s)), fds.ms(s)}

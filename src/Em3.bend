import Base
import ./Text.bend as T
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Check.bend as K
import ./Show.bend as S
import ./Cb.bend as Cb
import ./Ca.bend as Ca
import ./Em1.bend as E
import ./Em2.bend as F

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Em3: the C emitter's term machine: emit_expr, emit_body, emit_args,
# emit_each, emit_spin, emit_native, emit_intr, emit_clo, emit_ctr,
# emit_let, emit_fork, emit_match and emit_chain (comp.ts L1983-2645), one
# job machine (Bend has no mutual recursion). The machine holds the scope
# a call runs in; a call on `{ ...sc, rest }` sets rest and a job after it
# sets it back (Rest), so uses, spares and the segment stay shared as in
# comp.ts. Segment hand-offs are Em2's park/unpark.

# Values
# ------

type Mv is Data:
  MvV{v: E.Val}
  MvVs{vs: List<&2, E.Val>}
  MvO{v: Maybe<&2, E.Val>}

def mv.v(+vs: List<&2, Mv>) -> E.Val:
  match vs:
    case Con{MvV{v}, r}:
      v
    case _:
      E.val.new(Nil{}, Cb.BOX(), Nil{}, False{})

def mv.vs(+vs: List<&2, Mv>) -> List<&2, E.Val>:
  match vs:
    case Con{MvVs{xs}, r}:
      xs
    case _:
      Nil{}

def mv.tail(vs: List<&2, Mv>) -> List<&2, Mv>:
  match vs:
    case Con{x, r}:
      r
    case Nil{}:
      Nil{}

# Jobs
# ----

# emit_match's arms: a condition, the arm, and how its fields are read
type Fk is Data:
  FkRow{j: U32, n: U32, f: U32}
  FkU{}
  FkArr{leaf: Bool, el: Cb.Lay}
  FkNode{k: String}
  FkArm{k: String}

type ArmD is Data:
  ArmD{c: String, h: H.H, fk: Fk}

# the match's scrutinee word, value, layout, whether a word, its
# datatype's name, the other arguments and the destination
type MatC is Data:
  MatC{sw: String, u: E.Val, lay: Cb.Lay, word: Bool, ak: String, args: List<&2, E.Val>, dst: Maybe<&2, E.Val>}

# emit_fork's state: the let's binders (all), its body, its call count,
# whether it forks, the join's name, the bindings held over the fork; the
# calls, chains, binders and values left; each held word's stack place,
# the stack's depth, the call's index, the last binder's id, the scope's
# rest
type Fs is Data:
  Fs{ps: List<&2, H.H>, b: H.H, n: Nat, fork: Bool, name: String, hold: List<&2, E.Ub>, sps: List<&2, Cb.Sp>, chains: List<&2, H.H>, pl: List<&2, H.H>, xl: List<&2, H.H>, pos: Map<&2, U32>, depth: U32, i: Nat, prev: U32, rest0: List<&2, H.H>}

type J is Data:
  # emit_expr(sc, tm, ty0, at): pushes MvV
  XGo{tm: H.H, ty: Maybe<&2, H.H>, at: Maybe<&2, Cb.Lay>}
  # emit_body(sc, tm, ty0, args, dst)
  BGo{tm: H.H, ty: Maybe<&2, H.H>, args: List<&2, E.Val>, dst: Maybe<&2, E.Val>}
  # sc.rest set back
  Rest{rest: List<&2, H.H>}
  # emit_put(sc, dst, <the value on top>)
  PutV{dst: Maybe<&2, E.Val>}
  # emit_each: the terms left, their layouts and types, the values so far
  Each{xs: List<&2, H.H>, ats: List<&2, Cb.Lay>, tys: List<&2, H.H>, rest: List<&2, H.H>, acc: List<&2, E.Val>}
  EachPop{xs: List<&2, H.H>, ats: List<&2, Cb.Lay>, tys: List<&2, H.H>, rest: List<&2, H.H>, acc: List<&2, E.Val>}
  # emit_clo(sc, x, ty)
  CloGo{x: H.H, ty: Maybe<&2, H.H>}
  # emit_args(sc, ck, jump, fork)
  ArgsGo{ck: Cb.Sp, jump: Bool, fork: Bool}
  # emit_args: the arguments' terms (as written, stripped), layouts,
  # values so far (none: a variable), the scope's rest at the call
  Args{ck: Cb.Sp, jump: Bool, fork: Bool, lays: List<&2, Cb.Lay>, bw: List<&2, Bool>, xs: List<&2, H.H>, ss: List<&2, H.H>, vr: List<&2, H.H>, ls: List<&2, Cb.Lay>, acc: List<&2, Maybe<&2, E.Val>>, rest: List<&2, H.H>}
  ArgsPop{ck: Cb.Sp, jump: Bool, fork: Bool, lays: List<&2, Cb.Lay>, bw: List<&2, Bool>, xs: List<&2, H.H>, ss: List<&2, H.H>, vr: List<&2, H.H>, ls: List<&2, Cb.Lay>, acc: List<&2, Maybe<&2, E.Val>>, rest: List<&2, H.H>}
  # emit_spin's end, after its arguments
  SpinFin{ck: Cb.Sp}
  # emit_intr's end, after its arguments
  IntrFin{k: String, ck: Cb.Sp, ty: Maybe<&2, H.H>}
  # a foreign def short of its continuation: the closure, after its args
  FfiClo{fid: String}
  # emit_let's bind, after its value
  LetBind{k: String, p: H.H, b: H.H, A: H.H}
  # bind_dead(sc, rest)
  Dead{rest: List<&2, H.H>}
  # emit_body inlining a callee, after its arguments
  Inline{k: String, h: H.H, T: H.H, dst: Maybe<&2, E.Val>}
  # a jump to k, after its arguments
  JumpTo{k: String, bang: Bool}
  # emit_ctr's ends: a Nat over an expression, a word or Array, a node
  CtrNat{n: Nat, word: Cb.Lay}
  CtrWord{k: String, ak: String, el: Maybe<&2, H.H>, word: Maybe<&2, Cb.Lay>}
  CtrNode{k: String, lay: Cb.Lay, pos: Cb.Lay, key: String}
  # emit_match and emit_fork
  MatGo{x: H.H, ty: Maybe<&2, H.H>, args: List<&2, E.Val>, dst: Maybe<&2, E.Val>}
  ForkGo{x: H.H}
  ForkBlk{f: Fs, u0: List<&2, E.Ub>}
  ForkSeq{f: Fs}
  ForkArg{f: Fs}
  ForkCall{f: Fs, c: Cb.Sp, ch: H.H}
  # emit_chain over a match's arms: the arms left, the first's index and
  # the last's, one arm alone, the line the chain starts at, each arm's
  # alloc, the scope the chain runs in
  ChRun{arms: List<&2, ArmD>, i: Nat, last: Nat, one: Bool, at: Nat, al: List<&2, Maybe<&2, String>>, outer: E.Sc, cx: MatC}
  ArmEnd{arms: List<&2, ArmD>, i: Nat, last: Nat, one: Bool, at: Nat, n: Nat, al: List<&2, Maybe<&2, String>>, outer: E.Sc, cx: MatC}
  ChFin{one: Bool, at: Nat, al: List<&2, Maybe<&2, String>>}
  # the machine's scope: set (a closure's body), parked (a body's end)
  SetSc{sc: E.Sc}
  Park{}
  # a value pushed
  Push{v: E.Val}
  # comp.ts's die
  Die{m: String}

type M is Data:
  M{js: List<&2, J>, vs: List<&2, Mv>, sc: E.Sc, ms: E.EmSt}

# Helpers on the scope and state
# ------------------------------

def es.of(+ms: E.EmSt) -> Ca.Es:
  E.emst.es(ms)

def bk.of(+ms: E.EmSt) -> Cb.Bk:
  Ca.es.bk(E.emst.es(ms))

def w.of(+ms: E.EmSt) -> W.W:
  Cb.bk.w(Ca.es.bk(E.emst.es(ms)))

def real.of(+ms: E.EmSt) -> Map<&2, W.Td>:
  Cb.bk.real(Ca.es.bk(E.emst.es(ms)))

def sc.rest.set(+sc: E.Sc, rest: List<&2, H.H>) -> E.Sc:
  E.sc.set.rest(sc, rest)

def die(+m: String, +sc: E.Sc, +ms: E.EmSt, vs: List<&2, Mv>) -> M:
  M{Nil{}, vs, sc, E.emst.set.es(ms, Ca.es.die(E.emst.es(ms), m))}

# ty_all: the telescope's head (its quantity, domain and body closure)
def ty.all(+ms: E.EmSt, ty: Maybe<&2, H.H>) -> Cb.To:
  Cb.tele.open(w.of(ms), Cb.ty.or(ty))

def to.q(+o: Cb.To) -> C.Q:
  match o:
    case Cb.ToAll{q, k, A, cl}:
      q
    case Cb.ToEnd{r}:
      C.QM{}

def to.A(+o: Cb.To) -> H.H:
  match o:
    case Cb.ToAll{q, k, A, cl}:
      A
    case Cb.ToEnd{r}:
      r

# all.B(x)
def to.B(+real: Map<&2, W.Td>, o: Cb.To, x: H.H) -> H.H:
  match o:
    case Cb.ToAll{q, k, A, cl}:
      W.apc(real, cl, x)
    case Cb.ToEnd{r}:
      r

def q.none(q: C.Q) -> Bool:
  match q:
    case C.QN{}:
      True{}
    case _:
      False{}

# fun_live: a match, or a lambda whose parameter is live
def fun.live(+ms: E.EmSt, +x: H.H, ty: Maybe<&2, H.H>) -> Bool:
  match x:
    case H.HLam{k, i, cl, s, q}:
      Bool.not(q.none(to.q(ty.all(ms, ty))))
    case H.HMat{k, h, m, s}:
      True{}
    case H.HEfq{s}:
      True{}
    case _:
      False{}

def lay.of(+ms: E.EmSt, ty: Maybe<&2, H.H>) -> E.LayM:
  +r = Ca.es.lay.m(E.emst.es(ms), ty)
  E.LayM{Ca.layes.l(r), E.emst.set.es(ms, Ca.layes.es(r))}

def zeros(ks: List<&2, Cb.Ki>) -> List<&2, String>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, r}:
      "0ull" <> zeros(r)

# emit_zero
def emit.zero(+ms: E.EmSt, ty: Maybe<&2, H.H>, js: List<&2, J>, vs: List<&2, Mv>, +sc: E.Sc) -> M:
  +lr = lay.of(ms, ty)
  +lay = E.laym.l(lr)
  M{js, MvV{E.val.new(zeros(Cb.lay.ks(lay)), lay, Nil{}, False{})} <> vs, sc, E.laym.ms(lr)}

def peel.x(r: H.H & Maybe<&2, H.H>) -> H.H:
  (x, ty) = r
  x

def peel.ty(r: H.H & Maybe<&2, H.H>) -> Maybe<&2, H.H>:
  (x, ty) = r
  ty

def spine(+ms: E.EmSt, t: H.H) -> Cb.Sp & E.EmSt:
  +r = Ca.es.spine(E.emst.es(ms), t)
  (Ca.spes.sp(r), E.emst.set.es(ms, Ca.spes.es(r)))

def sp.of(r: Cb.Sp & E.EmSt) -> Cb.Sp:
  (s, m) = r
  s

def sp.ms(r: Cb.Sp & E.EmSt) -> E.EmSt:
  (s, m) = r
  m

def strip.all(xs: List<&2, H.H>) -> List<&2, H.H>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Cb.cf.strip(x) <> strip.all(r)

# x <> xs where c, else xs: a match, so xs is used once (Bool.pick took
# both sides, copying the rest at every cell and dropping one copy)
def hh.cons.if(c: Bool, +x: H.H, xs: List<&2, H.H>) -> List<&2, H.H>:
  match c:
    case True{}:
      x <> xs
    case False{}:
      xs

def vars.of(xs: List<&2, H.H>) -> List<&2, H.H>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, r}:
      hh.cons.if(F.is.var(x), x, vars.of(r))

def nonvars.of(xs: List<&2, H.H>) -> List<&2, H.H>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, r}:
      hh.cons.if(Bool.not(F.is.var(x)), x, nonvars.of(r))

def boxes(xs: List<&2, H.H>) -> List<&2, Cb.Lay>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Cb.BOX() <> boxes(r)

def lay.head(+ls: List<&2, Cb.Lay>) -> Maybe<&2, Cb.Lay>:
  List.head(&2, Cb.Lay, ls)

def h.head(+ls: List<&2, H.H>) -> Maybe<&2, H.H>:
  List.head(&2, H.H, ls)

def lay.tail(ls: List<&2, Cb.Lay>) -> List<&2, Cb.Lay>:
  List.tail(&2, Cb.Lay, ls)

def h.tail(ls: List<&2, H.H>) -> List<&2, H.H>:
  List.tail(&2, H.H, ls)

def val.ws.all(vs: List<&2, E.Val>) -> List<&2, String>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{+v, r}:
      List.append(&2, String, E.val.ws(v), val.ws.all(r))

type RfR is Data:
  RfR{m: Maybe<&2, H.H>, sc: E.Sc, ms: E.EmSt}

def rfr.m(+r: RfR) -> Maybe<&2, H.H>:
  match r:
    case RfR{m, sc, ms}:
      m

def rfr.sc(+r: RfR) -> E.Sc:
  match r:
    case RfR{m, sc, ms}:
      sc

def rfr.ms(+r: RfR) -> E.EmSt:
  match r:
    case RfR{m, sc, ms}:
      ms

# emit_refold's uses: each binding's count less x's uses plus got's
def refold.go(us: List<&2, E.Ub>, +x: H.H, +got: H.H, +sc: E.Sc, +ms: E.EmSt) -> E.ScM:
  match us:
    case Nil{}:
      E.ScM{sc, ms}
    case Con{E.Ub{+p, +pid, +b}, r}:
      +ux = Ca.es.uses(E.emst.es(ms), [x], pid)
      +ug = Ca.es.uses(Ca.ues.es(ux), [got], pid)
      +tot = (E.bind.n(b) + Ca.ues.u(ug) : U32)
      +n = Bool.pick(U32, U32.is_gt(tot, Ca.ues.u(ux)), (tot - Ca.ues.u(ux) : U32), 0)
      refold.go(r, x, got, E.bind.set(sc, p, b, n), E.emst.set.es(ms, Ca.ues.es(ug)))

def refold.at(o: F.Fo, +sc: E.Sc, +ms: E.EmSt, +x: H.H) -> RfR:
  match o:
    case F.FoNew{+got}:
      +r = refold.go(E.sc.uses(sc), x, got, sc, ms)
      RfR{Some{got}, E.scm.sc(r), E.scm.ms(r)}
    case _:
      RfR{None{}, sc, ms}

# emit_refold: the term folded, the uses moved to it; Some the new term
def refold(+sc: E.Sc, +ms: E.EmSt, +x: H.H) -> RfR:
  +fo = F.emit.fold(ms, x)
  refold.at(F.fom.o(fo), sc, F.fom.ms(fo), x)

# emit_args
# ---------

def arg.fact1(z: Bool, +def_k: String, a: H.H, es: Ca.Es) -> Ca.Es:
  match z:
    case True{}:
      Ca.facts.hot(es, def_k, Some{a}, True{}, False{})
    case False{}:
      es

# ck.all.forEach((a, q) => fact("arg", arg_key(k, q)) && facts_hot(...))
def args.facts(all: List<&2, H.H>, +k: String, +q: U32, +def_k: String, +es: Ca.Es) -> Ca.Es:
  match all:
    case Nil{}:
      es
    case Con{a, r}:
      args.facts(r, k, (q + 1 : U32), def_k, arg.fact1(Ca.fact(es, "arg", Ca.arg.key(k, q)), def_k, a, es))

type MvR is Data:
  MvR{vs: List<&2, Maybe<&2, E.Val>>, sc: E.Sc, ms: E.EmSt}

def mvr.vs(+r: MvR) -> List<&2, Maybe<&2, E.Val>>:
  match r:
    case MvR{vs, sc, ms}:
      vs

def mvr.sc(+r: MvR) -> E.Sc:
  match r:
    case MvR{vs, sc, ms}:
      sc

def mvr.ms(+r: MvR) -> E.EmSt:
  match r:
    case MvR{vs, sc, ms}:
      ms

# per argument: popped now (a variable not borrowed)
def pop.flags(vs: List<&2, Maybe<&2, E.Val>>, +bw: List<&2, Bool>) -> List<&2, Bool>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{None{}, r}:
      Bool.not(Maybe.default(&2, Bool, List.head(&2, Bool, bw), False{})) <> pop.flags(r, List.tail(&2, Bool, bw))
    case Con{Some{v}, r}:
      False{} <> pop.flags(r, List.tail(&2, Bool, bw))

# xs.forEach((x, i) => vs[i] ??= brw[i] ? null : bind_pop(sc, x, lays[i]))
def args.pop(ss: List<&2, H.H>, +ls: List<&2, Cb.Lay>, vs: List<&2, Maybe<&2, E.Val>>, fl: List<&2, Bool>, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, Maybe<&2, E.Val>>) -> MvR:
  match ss vs fl:
    case Con{s, sr} Con{v, vr} Con{True{}, fr}:
      +l = Maybe.default(&2, Cb.Lay, List.head(&2, Cb.Lay, ls), Cb.BOX())
      +p = E.bind.pop(sc, ms, s, Some{l})
      args.pop(sr, List.tail(&2, Cb.Lay, ls), vr, fr, E.vsc.sc(p), E.vsc.ms(p), Some{E.vsc.v(p)} <> acc)
    case Con{s, sr} Con{v, vr} Con{False{}, fr}:
      args.pop(sr, List.tail(&2, Cb.Lay, ls), vr, fr, sc, ms, v <> acc)
    case _ _ _:
      MvR{List.reverse(&2, Maybe<&2, E.Val>, acc), sc, ms}

def vars.count(vs: List<&2, H.H>, +pid: U32) -> U32:
  match vs:
    case Nil{}:
      0
    case Con{v, r}:
      (Bool.pick(U32, U32.is_eq(Cb.var.i(v), pid), 1, 0) + vars.count(r, pid) : U32)

def ms.own(+ms: E.EmSt, +v: E.Val, at: Maybe<&2, String>, held: Bool, +sc: E.Sc) -> E.EmSt:
  E.lssc.ms(E.val.own.ss(v, at, held, sc, ms))

# ctr_packed
def ctr.packed.at(s: H.H, +ms: E.EmSt) -> E.BM:
  match s:
    case H.HCtr{+k, x, sp}:
      +nr = Ca.es.node(E.emst.es(ms), k)
      E.BM{Cb.lay.packed(Ca.layes.l(nr)), E.emst.set.es(ms, Ca.layes.es(nr))}
    case _:
      E.BM{False{}, ms}

def ctr.packed(+ms: E.EmSt, t: H.H) -> E.BM:
  ctr.packed.at(Cb.cf.strip(t), ms)

# the last of emit_args's steps for one argument: val_to, then own it
def own.fin(z: Bool, +v: E.Val, +at: String, +sc: E.Sc, +ms: E.EmSt) -> E.EmSt:
  match z:
    case True{}:
      ms.own(ms, v, Some{at}, False{}, sc)
    case False{}:
      ms

def own.brw2(skip: Bool, +s: H.H, +v: E.Val, +at: String, +sc: E.Sc, +ms: E.EmSt) -> E.EmSt:
  match skip:
    case True{}:
      ms
    case False{}:
      +pk = ctr.packed(ms, s)
      own.fin(Bool.not(E.bm.z(pk)), v, at, sc, E.bm.ms(pk))

def own.brw(brw: Bool, +nul: Bool, +same: Bool, +s: H.H, +v: E.Val, +at: String, +sc: E.Sc, +ms: E.EmSt) -> E.EmSt:
  match brw:
    case False{}:
      ms.own(ms, v, None{}, False{}, sc)
    case True{}:
      own.brw2(Bool.and(nul, same), s, v, at, sc, ms)

# val_to, then own
def own.tail(+nul: Bool, +b: E.Val, +s: H.H, +at: String, +lay: Cb.Lay, +brw: Bool, +sc: E.Sc, +ms: E.EmSt) -> E.VSc:
  +vt = E.val.to(sc, ms, b, lay)
  +v = E.vsc.v(vt)
  +same = Cb.lay.eq(E.val.lay(b), lay)
  E.VSc{v, E.vsc.sc(vt), own.brw(brw, nul, same, s, v, at, E.vsc.sc(vt), E.vsc.ms(vt))}

# a borrowed variable: lent if it lives on (or is twinned in a call),
# else lent to the callee; its binding dropped or counted down
def own.var.lend(z: Bool, +bd: E.Bind, +at: String, +jump: Bool, +sc: E.Sc, +ms: E.EmSt) -> E.EmSt:
  match z:
    case True{}:
      E.emst.add.lent(ms, at)
    case False{}:
      ms.own(ms, E.bind.val(bd), Some{at}, Bool.not(jump), sc)

def own.var.keep(drop: Bool, fork: Bool, +s: H.H, +pid: U32, +bd: E.Bind, +sc: E.Sc) -> E.Sc:
  match drop fork:
    case True{} _:
      E.sc.set.uses(sc, E.ub.del(E.sc.uses(sc), pid))
    case False{} False{}:
      +n = E.bind.n(bd)
      E.bind.set(sc, s, bd, Bool.pick(U32, U32.is_gt(n, 2), (n - 1 : U32), 1))
    case False{} True{}:
      sc

def own.var(m: Maybe<&2, E.Bind>, +s: H.H, +pid: U32, +at: String, +lay: Cb.Lay, +brw: Bool, +jump: Bool, +fork: Bool, +vars: List<&2, H.H>, +sc: E.Sc, +ms: E.EmSt) -> E.VSc:
  match m:
    case None{}:
      own.tail(True{}, E.val.new(Nil{}, Cb.BOX(), Nil{}, False{}), s, at, lay, brw, sc, ms)
    case Some{+bd}:
      +twin = U32.is_gt(vars.count(vars, pid), 1)
      +ur = Ca.es.uses(E.emst.es(ms), E.sc.rest(sc), pid)
      +dead = U32.is_eq(Ca.ues.u(ur), 0)
      +ms1 = E.emst.set.es(ms, Ca.ues.es(ur))
      +ms2 = own.var.lend(Bool.or(Bool.not(dead), Bool.and(Bool.not(jump), twin)), bd, at, jump, sc, ms1)
      +drop = Bool.and(Bool.and(dead, Bool.not(twin)), List.is_empty(&2, String, E.val.owned(E.bind.val(bd))))
      own.tail(True{}, E.bind.val(bd), s, at, lay, brw, own.var.keep(drop, fork, s, pid, bd, sc), ms2)

def own.one(b: Maybe<&2, E.Val>, +s: H.H, +at: String, +lay: Cb.Lay, +brw: Bool, +jump: Bool, +fork: Bool, +vars: List<&2, H.H>, +sc: E.Sc, +ms: E.EmSt) -> E.VSc:
  match b:
    case Some{v}:
      own.tail(False{}, v, s, at, lay, brw, sc, ms)
    case None{}:
      +pid = Cb.var.i(s)
      own.var(E.ub.find(E.sc.uses(sc), pid), s, pid, at, lay, brw, jump, fork, vars, sc, ms)

def args.own(ss: List<&2, H.H>, vs: List<&2, Maybe<&2, E.Val>>, +ls: List<&2, Cb.Lay>, +bw: List<&2, Bool>, +k: String, +i: U32, +jump: Bool, +fork: Bool, +vars: List<&2, H.H>, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, E.Val>) -> E.VsSc:
  match ss vs:
    case Con{s, sr} Con{b, vr}:
      +l = Maybe.default(&2, Cb.Lay, List.head(&2, Cb.Lay, ls), Cb.BOX())
      +w = Maybe.default(&2, Bool, List.head(&2, Bool, bw), False{})
      +r = own.one(b, s, Ca.arg.key(k, i), l, w, jump, fork, vars, sc, ms)
      args.own(sr, vr, List.tail(&2, Cb.Lay, ls), List.tail(&2, Bool, bw), k, (i + 1 : U32), jump, fork, vars, E.vsc.sc(r), E.vsc.ms(r), E.vsc.v(r) <> acc)
    case _ _:
      E.VsSc{List.reverse(&2, E.Val, acc), sc, ms}

# Text
# ----

def str.join(+sep: String, xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{x, Nil{}}:
      x
    case Con{x, r}:
      x ++ sep ++ str.join(sep, r)

# Bend.u32_from_term: a U32 or F32 literal, or its 32-bit word tree
type Uf is Data:
  UfGo{w: H.H, n: U32, i: U32}
  UfEnd{m: Maybe<&2, U32>}

def uf.bitv(s: H.H) -> Maybe<&2, Bool>:
  match s:
    case H.HCtr{+k, Nil{}, sp}:
      Bool.pick(Maybe<&2, Bool>, String.eq(k, "True"), Some{True{}}, Bool.pick(Maybe<&2, Bool>, String.eq(k, "False"), Some{False{}}, None{}))
    case _:
      None{}

def uf.bit(m: Maybe<&2, Bool>, r: H.H, +n: U32, +i: U32) -> Uf:
  match m:
    case Some{z}:
      UfGo{r, Bool.pick(U32, z, (n + U32.shln(1, U32.to_nat(i)) : U32), n), (i + 1 : U32)}
    case None{}:
      UfEnd{None{}}

def uf.ctr(con: Bool, nil: Bool, xs: List<&2, H.H>, +n: U32, +i: U32) -> Uf:
  match con nil xs:
    case True{} _ Con{b, Con{r, Nil{}}}:
      uf.bit(uf.bitv(H.h.strip(b)), r, n, i)
    case False{} True{} Nil{}:
      UfEnd{Bool.pick(Maybe<&2, U32>, U32.is_eq(i, 32), Some{n}, None{})}
    case _ _ _:
      UfEnd{None{}}

def uf.step(s: H.H, +n: U32, +i: U32) -> Uf:
  match s:
    case H.HCtr{+k, xs, sp}:
      uf.ctr(String.eq(k, "WCon"), String.eq(k, "WNil"), xs, n, i)
    case _:
      UfEnd{None{}}

def uf.go(fuel: Nat, u: Uf) -> Maybe<&2, U32>:
  match fuel u:
    case 0n _:
      None{}
    case 1n+f UfGo{w, n, i}:
      uf.go(f, uf.step(H.h.strip(w), n, i))
    case _ UfEnd{m}:
      m

def uf.top(ok: Bool, xs: List<&2, H.H>) -> Maybe<&2, U32>:
  match ok xs:
    case True{} Con{w, Nil{}}:
      uf.go(64n, UfGo{w, 0, 0})
    case _ _:
      None{}

def u32.of.at(s: H.H, +k: String) -> Maybe<&2, U32>:
  match s:
    case H.HU32{v, sp}:
      Bool.pick(Maybe<&2, U32>, String.eq(k, "U32"), Some{v}, None{})
    case H.HF32{v, sp}:
      Bool.pick(Maybe<&2, U32>, String.eq(k, "F32"), Some{v}, None{})
    case H.HCtr{+ck, xs, sp}:
      uf.top(String.eq(ck, k), xs)
    case _:
      None{}

def u32.of(t: H.H, +k: String) -> Maybe<&2, U32>:
  u32.of.at(H.h.strip(t), k)

# nat_peel(x, emit_refold): the Succ layers counted, through each layer's
# refold; the rest (none: a literal or Zero)
type Np is Data:
  NpGo{t: H.H, n: Nat, sc: E.Sc, ms: E.EmSt}
  NpEnd{b: Maybe<&2, H.H>, n: Nat, sc: E.Sc, ms: E.EmSt}

def np.ctr(succ: Bool, xs: List<&2, H.H>, +n: Nat, +sc: E.Sc, +ms: E.EmSt) -> Np:
  match succ:
    case True{}:
      NpGo{Maybe.default(&2, H.H, List.last(&2, H.H, xs), H.HEfq{C.NoSp{}}), Nat.add(n, 1n), sc, ms}
    case False{}:
      NpEnd{None{}, n, sc, ms}

def np.at(s: H.H, +n: Nat, +sc: E.Sc, +ms: E.EmSt) -> Np:
  match s:
    case H.HCtr{+k, xs, sp}:
      np.ctr(String.eq(k, "Succ"), xs, n, sc, ms)
    case H.HNat{v, sp}:
      NpEnd{None{}, Nat.add(n, U32.to_nat(v)), sc, ms}
    case H.HBig{v, sp}:
      NpEnd{None{}, Nat.add(n, v), sc, ms}
    case s2:
      NpEnd{Some{s2}, n, sc, ms}

def np.next(p: Np) -> Np:
  match p:
    case NpGo{+t, n, sc, ms}:
      +r = refold(sc, ms, t)
      np.at(H.h.strip(Maybe.default(&2, H.H, rfr.m(r), t)), n, rfr.sc(r), rfr.ms(r))
    case p2:
      p2

def np.go(fuel: Nat, p: Np) -> Np:
  match fuel p:
    case 0n _:
      p
    case 1n+f NpGo{t, n, sc, ms}:
      np.go(f, np.next(NpGo{t, n, sc, ms}))
    case _ p2:
      p2

# emit_native: the spin's unit (once per def) and its name
def emit.native(+sc: E.Sc, +ms: E.EmSt, +k: String) -> E.SSc:
  +nr = Ca.name.id("spin_", k, E.emst.es(ms))
  +name = Ca.ses.s(nr)
  +es = Ca.es.uk.add(Ca.ses.es(nr), "spin " ++ k, Ca.UkSpin{"spin " ++ k, name, k})
  E.SSc{name, E.seg.ref(sc, name), E.emst.set.es(ms, es)}

# emit_spin's end
# ---------------

def spin.outs(ks: List<&2, Cb.Ki>, +o: String, +j: U32) -> List<&2, String>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{Cb.KW{}, r}:
      ("(u32)" ++ o ++ "[" ++ U32.show(j) ++ "]") <> spin.outs(r, o, (j + 1 : U32))
    case Con{kd, r}:
      (o ++ "[" ++ U32.show(j) ++ "]") <> spin.outs(r, o, (j + 1 : U32))

def locals.o(ws: List<&2, String>, es: Ca.Es) -> Ca.Es:
  match ws:
    case Nil{}:
      es
    case Con{w, r}:
      locals.o(r, Ca.es.local.set(es, w, "o"))

type LsM is Data:
  LsM{ss: List<&2, String>, sc: E.Sc, ms: E.EmSt}

def spin.x1(q: Bool, +w: String, +sc: E.Sc, +ms: E.EmSt) -> E.LsSc:
  match q:
    case False{}:
      E.LsSc{[w], sc, ms}
    case True{}:
      +ar = E.emit.alias(sc, ms, w, "a", Nil{})
      E.LsSc{[E.ssc.s(ar), E.arr.loc(E.ssc.sc(ar), E.ssc.ms(ar), E.ssc.s(ar))], E.ssc.sc(ar), E.ssc.ms(ar)}

# a word's arguments: an Array's is its alias and its location
def spin.xs(ws: List<&2, String>, +ks: List<&2, Cb.Ki>, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, String>) -> E.LsSc:
  match ws:
    case Nil{}:
      E.LsSc{acc, sc, ms}
    case Con{w, r}:
      +kd = Maybe.default(&2, Cb.Ki, List.head(&2, Cb.Ki, ks), Cb.KD{})
      +x = spin.x1(E.arr.q(kd, E.emst.es(ms)), w, sc, ms)
      spin.xs(r, List.tail(&2, Cb.Ki, ks), E.lssc.sc(x), E.lssc.ms(x), List.append(&2, String, acc, E.lssc.ss(x)))

def var.probes(xs: List<&2, H.H>) -> List<&2, H.H>:
  vars.of(strip.all(xs))

def spin.fin(+ck: Cb.Sp, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +ws = val.ws.all(mv.vs(vs))
  +k = Maybe.default(&2, String, Cb.sp.k(ck), "")
  +fr = Ca.es.fun(E.emst.es(ms), k)
  +f = Ca.fnes.f(fr)
  +ms1 = E.emst.set.es(ms, Ca.fnes.es(fr))
  +nr = emit.native(sc, ms1, k)
  +name = E.ssc.s(nr)
  +or = E.name.local(E.ssc.sc(nr), E.ssc.ms(nr), "o")
  +o = E.ssc.s(or)
  +ret = Cb.fn.ret(f)
  +outs = spin.outs(Cb.lay.ks(ret), o, 0)
  +ms2 = E.emst.set.es(E.ssc.ms(or), locals.o(outs, E.emst.es(E.ssc.ms(or))))
  +out = E.val.new(outs, ret, Nil{}, False{})
  +sc2 = E.file.push(E.ssc.sc(or), ["Term " ++ o ++ "[" ++ Nat.show(List.length(&2, String, outs)) ++ "];"])
  +xr = spin.xs(ws, Cb.lays.ks(Cb.fn.lays.of(f)), sc2, ms2, Nil{})
  +sc3 = F.block.open(E.lssc.sc(xr), "if (" ++ name ++ "(" ++ str.join(", ", List.append(&2, String, ["e", o], E.lssc.ss(xr))) ++ ") == 0) {")
  +sc4 = F.block.close(E.file.push(sc3, ["return 0;"]))
  +bd = E.bind.dead.ps(sc4, E.lssc.ms(xr), E.sc.rest(sc4), var.probes(Cb.sp.xs(ck)))
  M{js, MvV{out} <> mv.tail(vs), E.scm.sc(bd), E.scm.ms(bd)}

# emit_intr's end
# ---------------

def is.arr.read(+k: String) -> Bool:
  Bool.or(Bool.or(String.eq(k, "Array.get"), String.eq(k, "Array.get_unchecked")), Bool.or(String.eq(k, "Array.new"), String.eq(k, "Array.clone")))

def intr.hot3(z: Bool, +all: List<&2, H.H>, +def_k: String, +ms: E.EmSt) -> E.EmSt:
  match z:
    case False{}:
      ms
    case True{}:
      E.emst.set.es(ms, Ca.facts.hot(E.emst.es(ms), def_k, List.head(&2, H.H, all), True{}, False{}))

def intr.hot2(z: Bool, +k: String, +all: List<&2, H.H>, +def_k: String, +ms: E.EmSt) -> E.EmSt:
  match z:
    case False{}:
      ms
    case True{}:
      +pk = ctr.packed(ms, Maybe.default(&2, H.H, List.get(&2, H.H, all, 2n), H.HEfq{C.NoSp{}}))
      +hot = Bool.not(Bool.and(String.eq(k, "Array.new"), E.bm.z(pk)))
      intr.hot3(hot, all, def_k, E.bm.ms(pk))

def intr.hot1(z: Bool, +k: String, +all: List<&2, H.H>, +def_k: String, +ms: E.EmSt) -> E.EmSt:
  match z:
    case False{}:
      ms
    case True{}:
      +el = Ca.es.el(E.emst.es(ms), Maybe.default(&2, H.H, List.head(&2, H.H, all), H.HEfq{C.NoSp{}}))
      intr.hot2(Cb.ki.has_box(Cb.lay.ks(Ca.layes.l(el))), k, all, def_k, E.emst.set.es(ms, Ca.layes.es(el)))

# the arguments' first words, each at its parameter's layout and owned
def intr.pass1(vs: List<&2, E.Val>, +ls: List<&2, Cb.Lay>, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, String>) -> E.LsSc:
  match vs:
    case Nil{}:
      E.LsSc{List.reverse(&2, String, acc), sc, ms}
    case Con{v, r}:
      +l = Maybe.default(&2, Cb.Lay, List.head(&2, Cb.Lay, ls), Cb.BOX())
      +vt = E.val.to(sc, ms, v, l)
      +ow = E.val.own.ss(E.vsc.v(vt), None{}, False{}, E.vsc.sc(vt), E.vsc.ms(vt))
      +w = Maybe.default(&2, String, List.head(&2, String, E.lssc.ss(ow)), "")
      intr.pass1(r, List.tail(&2, Cb.Lay, ls), E.lssc.sc(ow), E.lssc.ms(ow), w <> acc)

def bare.alias(z: Bool, +w: String, +sc: E.Sc, +ms: E.EmSt) -> E.SSc:
  match z:
    case True{}:
      E.SSc{w, sc, ms}
    case False{}:
      E.emit.alias(sc, ms, w, "a", Nil{})

# an operand not bare (a variable or constant) gets an alias
def intr.pass2(ws: List<&2, String>, +xs: List<&2, H.H>, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, String>) -> E.LsSc:
  match ws:
    case Nil{}:
      E.LsSc{List.reverse(&2, String, acc), sc, ms}
    case Con{w, r}:
      +x = Maybe.default(&2, H.H, List.head(&2, H.H, xs), H.HEfq{C.NoSp{}})
      +a = bare.alias(Cb.op.bare(x), w, sc, ms)
      intr.pass2(r, List.tail(&2, H.H, xs), E.ssc.sc(a), E.ssc.ms(a), E.ssc.s(a) <> acc)

def intr.at(i: Ca.Intr, +k: String, +ck: Cb.Sp, ty: Maybe<&2, H.H>, +args: List<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match i:
    case Ca.IntrArr{}:
      +el = Ca.es.el(E.emst.es(ms), Maybe.default(&2, H.H, List.head(&2, H.H, Cb.sp.all(ck)), H.HEfq{C.NoSp{}}))
      +r = E.arr.op(sc, E.emst.set.es(ms, Ca.layes.es(el)), k, Ca.layes.l(el), args)
      M{js, MvV{E.vsc.v(r)} <> vs, E.vsc.sc(r), E.vsc.ms(r)}
    case Ca.Intr1{c}:
      +fr = Ca.es.fun(E.emst.es(ms), k)
      +p1 = intr.pass1(args, Cb.fn.lays.of(Ca.fnes.f(fr)), sc, E.emst.set.es(ms, Ca.fnes.es(fr)), Nil{})
      +p2 = intr.pass2(E.lssc.ss(p1), Cb.sp.args(ck), E.lssc.sc(p1), E.lssc.ms(p1), Nil{})
      +lr = lay.of(E.lssc.ms(p2), ty)
      +lay = E.laym.l(lr)
      +out = E.val.new([Ca.tpl(c, E.lssc.ss(p2))], Bool.pick(Cb.Lay, Nat.is_eq(Cb.lay.n(lay), 1n), lay, Cb.BOX()), Nil{}, False{})
      M{js, MvV{out} <> vs, E.lssc.sc(p2), E.laym.ms(lr)}
    case Ca.Intr2{c0, c1}:
      +fr = Ca.es.fun(E.emst.es(ms), k)
      +p1 = intr.pass1(args, Cb.fn.lays.of(Ca.fnes.f(fr)), sc, E.emst.set.es(ms, Ca.fnes.es(fr)), Nil{})
      +p2 = intr.pass2(E.lssc.ss(p1), Cb.sp.args(ck), E.lssc.sc(p1), E.lssc.ms(p1), Nil{})
      +as = E.lssc.ss(p2)
      +lr = lay.of(E.lssc.ms(p2), ty)
      +a0 = E.emit.alias(E.lssc.sc(p2), E.laym.ms(lr), Ca.tpl(c0, as), "a", Nil{})
      +a1 = E.emit.alias(E.ssc.sc(a0), E.ssc.ms(a0), Ca.tpl(c1, as), "a", Nil{})
      M{js, MvV{E.val.new([E.ssc.s(a0), E.ssc.s(a1)], E.laym.l(lr), Nil{}, False{})} <> vs, E.ssc.sc(a1), E.ssc.ms(a1)}
    case Ca.IntrNo{}:
      die("bendbis: no intrinsic " ++ k, sc, ms, vs)

def intr.fin(+k: String, +ck: Cb.Sp, ty: Maybe<&2, H.H>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +ms1 = intr.hot1(is.arr.read(k), k, Cb.sp.all(ck), E.sc.def(sc), ms)
  intr.at(Ca.intr.c(bk.of(ms1), k), k, ck, ty, mv.vs(vs), js, mv.tail(vs), sc, ms1)

# a foreign def short of its continuation: its arguments boxed into a
# closure over its entry
def boxes.of(vs: List<&2, E.Val>, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, String>) -> E.LsSc:
  match vs:
    case Nil{}:
      E.LsSc{List.reverse(&2, String, acc), sc, ms}
    case Con{v, r}:
      +b = E.val.box(sc, ms, v)
      boxes.of(r, E.ssc.sc(b), E.ssc.ms(b), E.ssc.s(b) <> acc)

def ffi.clo(+fid: String, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +bs = boxes.of(mv.vs(vs), sc, ms, Nil{})
  +c = E.seg.clo(E.lssc.sc(bs), E.lssc.ms(bs), fid, E.lssc.ss(bs))
  M{js, MvV{E.val.new([E.ssc.s(c)], Cb.BOX(), Nil{}, False{})} <> mv.tail(vs), E.ssc.sc(c), E.ssc.ms(c)}

# emit_clo
# --------

type UbM is Data:
  UbM{us: List<&2, E.Ub>, ms: E.EmSt}

def ubm.us(+r: UbM) -> List<&2, E.Ub>:
  match r:
    case UbM{us, ms}:
      us

def ubm.ms(+r: UbM) -> E.EmSt:
  match r:
    case UbM{us, ms}:
      ms

# the bindings x uses
def clo.live(us: List<&2, E.Ub>, +x: H.H, +ms: E.EmSt, +acc: List<&2, E.Ub>) -> UbM:
  match us:
    case Nil{}:
      UbM{List.reverse(&2, E.Ub, acc), ms}
    case Con{E.Ub{+p, +pid, +b}, r}:
      +ur = Ca.es.uses(E.emst.es(ms), [x], pid)
      +ms1 = E.emst.set.es(ms, Ca.ues.es(ur))
      clo.live(r, x, ms1, Bool.pick(List<&2, E.Ub>, U32.is_gt(Ca.ues.u(ur), 0), E.Ub{p, pid, b} <> acc, acc))

# each captured: counted as one use, then popped boxed
def clo.pops(live: List<&2, E.Ub>, +x: H.H, +sc: E.Sc, +ms: E.EmSt) -> E.ScM:
  match live:
    case Nil{}:
      E.ScM{sc, ms}
    case Con{E.Ub{+p, +pid, +b}, r}:
      +ur = Ca.es.uses(E.emst.es(ms), [x], pid)
      +n = ((E.bind.n(b) + 1 : U32) - Ca.ues.u(ur) : U32)
      +sc1 = E.bind.set(sc, p, b, n)
      +pr = E.bind.pop(sc1, E.emst.set.es(ms, Ca.ues.es(ur)), p, Some{Cb.BOX()})
      clo.pops(r, x, E.vsc.sc(pr), E.vsc.ms(pr))

def clo.words(live: List<&2, E.Ub>, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, String>) -> E.LsSc:
  match live:
    case Nil{}:
      E.LsSc{acc, sc, ms}
    case Con{E.Ub{p, pid, b}, r}:
      +ow = E.val.own.ss(E.bind.val(b), None{}, False{}, sc, ms)
      clo.words(r, E.lssc.sc(ow), E.lssc.ms(ow), List.append(&2, String, acc, E.lssc.ss(ow)))

def clo.go(+x: H.H, +ty: Maybe<&2, H.H>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +lv = clo.live(E.sc.uses(sc), x, ms, Nil{})
  +live = ubm.us(lv)
  +pp = clo.pops(live, x, sc, ubm.ms(lv))
  +wr = clo.words(live, E.scm.sc(pp), E.scm.ms(pp), Nil{})
  +nm = E.emst.seg.name(E.lssc.ms(wr), "c")
  +name = E.sm.s(nm)
  +fr = F.ms.fid(E.sm.ms(nm), name)
  +cr = E.seg.clo(E.lssc.sc(wr), E.sm.ms(fr), E.sm.s(fr), E.lssc.ss(wr))
  +xr = E.name.local(E.ssc.sc(cr), E.ssc.ms(cr), "x")
  +arg = E.val.new([E.ssc.s(xr)], Cb.BOX(), Nil{}, False{})
  +old = E.ssc.sc(xr)
  +op = E.seg.open(old, E.ssc.ms(xr), name, Cb.BOX(), None{}, live, arg, [x])
  M{SetSc{E.scm.sc(op)} <> BGo{x, ty, [arg], None{}} <> Park{} <> SetSc{old} <> Push{E.val.new([E.ssc.s(cr)], Cb.BOX(), Nil{}, False{})} <> js, vs, old, E.scm.ms(op)}

# emit_let's bind
def let.bind(+k: String, +p: H.H, +b: H.H, +A: H.H, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +vh = E.val.hold(sc, ms, mv.v(vs), k)
  +bu = E.bind.uses(E.vsc.sc(vh), E.vsc.ms(vh), p, E.vsc.v(vh), [b], A)
  M{js, mv.tail(vs), E.scm.sc(bu), E.scm.ms(bu)}

# emit_ctr
# --------

def adt.k(t: H.H) -> String:
  match t:
    case H.HAdt{k, x, r, s}:
      k
    case _:
      ""

def cr.f(m: Maybe<&2, W.Cr>) -> String:
  match m:
    case Some{W.Cr{k, n, T, f}}:
      f
    case None{}:
      ""

def cr.or(m: Maybe<&2, W.Cr>) -> W.Cr:
  Maybe.default(&2, W.Cr, m, W.Cr{"", 0, H.HEfq{C.NoSp{}}, ""})

def td.n(t: W.Td) -> U32:
  match t:
    case W.TdAdt{n, g, T, c, b}:
      n
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      n
    case _:
      0

def words.of(vs: List<&2, E.Val>) -> List<&2, String>:
  val.ws.all(vs)

def rs.of(vs: List<&2, E.Val>) -> List<&2, Maybe<&2, String>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{+v, r}:
      List.append(&2, Maybe<&2, String>, E.val.rs(v), rs.of(r))

def stat.all(vs: List<&2, E.Val>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case Con{+v, r}:
      Bool.and(E.val.stat(v), stat.all(r))

def pad.ws(ks: List<&2, Cb.Ki>, ws: List<&2, String>) -> List<&2, String>:
  match ks ws:
    case Nil{} _:
      Nil{}
    case Con{k, kr} Con{w, wr}:
      w <> pad.ws(kr, wr)
    case Con{k, kr} Nil{}:
      "0" <> pad.ws(kr, Nil{})

def shift.ws(ws: List<&2, String>, +i: U32) -> List<&2, String>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, r}:
      ("((u64)" ++ w ++ " << " ++ U32.show(i) ++ ")") <> shift.ws(r, (i + 1 : U32))

def index.of(xs: List<&2, String>, +k: String, +i: U32) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, r}:
      Bool.pick(U32, String.eq(x, k), i, index.of(r, k, (i + 1 : U32)))

# vs.map((f, j) => val_to(sc, f, ls[j]))
def vals.to(vs: List<&2, E.Val>, +ls: List<&2, Cb.Lay>, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, E.Val>) -> E.VsSc:
  match vs:
    case Nil{}:
      E.VsSc{List.reverse(&2, E.Val, acc), sc, ms}
    case Con{v, r}:
      +l = Maybe.default(&2, Cb.Lay, List.head(&2, Cb.Lay, ls), Cb.BOX())
      +t = E.val.to(sc, ms, v, l)
      vals.to(r, List.tail(&2, Cb.Lay, ls), E.vsc.sc(t), E.vsc.ms(t), E.vsc.v(t) <> acc)

def nones(n: Nat) -> List<&2, Maybe<&2, String>>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      None{} <> nones(p)

def ctr.out(box: Bool, +k: String, +v: E.Val, +sc: E.Sc, +ms: E.EmSt) -> E.VSc:
  match box:
    case False{}:
      E.VSc{v, sc, ms}
    case True{}:
      +ow = E.val.own.ss(v, None{}, False{}, sc, ms)
      +b = E.ctr.build(E.lssc.sc(ow), E.lssc.ms(ow), k, E.lssc.ss(ow), E.val.stat(v))
      E.VSc{E.val.new([E.ssc.s(b)], Cb.BOX(), Nil{}, E.val.stat(v)), E.ssc.sc(b), E.ssc.ms(b)}

# FL.consts by a constant's key; "" (a term K.low cannot key) is none
def const.get(+ms: E.EmSt, +key: String) -> Maybe<&2, E.Val>:
  Bool.pick(Maybe<&2, E.Val>, String.eq(key, ""), None{}, E.emst.const.get(ms, key))

def const.keep(z: Bool, +key: String, +v: E.Val, +ms: E.EmSt) -> E.EmSt:
  match z:
    case True{}:
      E.emst.const.set(ms, key, v)
    case False{}:
      ms

# a node's end: its fields at their layouts, the tag first; boxed unless
# its place takes it unboxed; a constant one kept
def ctr.node(+k: String, +lay: Cb.Lay, +pos: Cb.Lay, +key: String, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +xs = mv.vs(vs)
  +ar = Cb.lay.ar(lay)
  +fs = vals.to(xs, Cb.lay.arm.of(ar, k), sc, ms, Nil{})
  +names = Cb.arms.names(ar)
  +multi = Nat.is_gt(List.length(&2, String, names), 1n)
  +tag : List<&2, String> = Bool.pick(List<&2, String>, multi, [U32.show(index.of(names, k, 0))], Nil{})
  +ws = List.append(&2, String, tag, words.of(E.vssc.vs(fs)))
  +rs = List.append(&2, Maybe<&2, String>, nones(List.length(&2, String, tag)), rs.of(E.vssc.vs(fs)))
  +v = E.val.new(pad.ws(Cb.lay.ks(lay), ws), lay, rs, stat.all(xs))
  +o = ctr.out(Cb.lay.is_box(pos), k, v, E.vssc.sc(fs), E.vssc.ms(fs))
  +out = E.vsc.v(o)
  M{js, MvV{out} <> mv.tail(vs), E.vsc.sc(o), const.keep(Bool.and(E.val.stat(out), Bool.not(String.eq(key, ""))), key, out, E.vsc.ms(o))}

def ctr.word.at(arr: Bool, leaf: Bool, +xs: List<&2, E.Val>, +v0: E.Val, +el: Maybe<&2, H.H>, +lay: Cb.Lay, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match arr leaf:
    case True{} True{}:
      +er = Ca.es.el(E.emst.es(ms), Maybe.default(&2, H.H, el, H.HEfq{C.NoSp{}}))
      +a = E.arr.new(sc, E.emst.set.es(ms, Ca.layes.es(er)), "0", v0, Ca.layes.l(er))
      M{js, MvV{E.val.new([E.ssc.s(a)], lay, Nil{}, False{})} <> mv.tail(vs), E.ssc.sc(a), E.ssc.ms(a)}
    case True{} False{}:
      +v1 = Maybe.default(&2, E.Val, List.get(&2, E.Val, xs, 1n), v0)
      +o0 = E.val.own.ss(v0, None{}, False{}, sc, ms)
      +o1 = E.val.own.ss(v1, None{}, False{}, E.lssc.sc(o0), E.lssc.ms(o0))
      +w0 = Maybe.default(&2, String, List.head(&2, String, E.lssc.ss(o0)), "")
      +w1 = Maybe.default(&2, String, List.head(&2, String, E.lssc.ss(o1)), "")
      M{js, MvV{E.val.new(["blk_node(e, " ++ w0 ++ ", " ++ w1 ++ ")"], lay, Nil{}, False{})} <> mv.tail(vs), E.lssc.sc(o1), E.lssc.ms(o1)}
    case False{} _:
      +ws = E.val.ws(v0)
      +w = Bool.pick(String, Nat.is_gt(List.length(&2, String, ws), 1n), "(" ++ str.join(" | ", shift.ws(ws, 0)) ++ ")", "term_word(e, " ++ Maybe.default(&2, String, List.head(&2, String, ws), "") ++ ")")
      M{js, MvV{E.val.new([w], lay, Nil{}, False{})} <> mv.tail(vs), sc, ms}

def ctr.word(+k: String, +ak: String, +el: Maybe<&2, H.H>, +word: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +xs = mv.vs(vs)
  +v0 = Maybe.default(&2, E.Val, List.head(&2, E.Val, xs), E.val.new(Nil{}, Cb.BOX(), Nil{}, False{}))
  +lay = Maybe.default(&2, Cb.Lay, word, Cb.BOX())
  ctr.word.at(String.eq(ak, "Array"), String.eq(k, "ALeaf"), xs, v0, el, lay, js, vs, sc, ms)

def ctr.nat.end(p: Np, +word: Cb.Lay, +adt: H.H, js: List<&2, J>, +vs: List<&2, Mv>) -> M:
  match p:
    case NpEnd{None{}, n, sc, ms}:
      M{js, MvV{E.val.new([Nat.show(n) ++ "ull"], word, Nil{}, True{})} <> vs, sc, ms}
    case NpEnd{Some{b}, n, sc, ms}:
      M{XGo{b, Some{adt}, None{}} <> CtrNat{n, word} <> js, vs, sc, ms}
    case NpGo{t, n, sc, ms}:
      die("bendbis: nat_peel ran out of fuel", sc, ms, vs)

def ctr.nat(+n: Nat, +word: Cb.Lay, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +w = Maybe.default(&2, String, List.head(&2, String, E.val.ws(mv.v(vs))), "")
  M{js, MvV{E.val.new(["nat_chk(e, " ++ w ++ " + " ++ Nat.show(n) ++ ")"], word, Nil{}, False{})} <> mv.tail(vs), sc, ms}

def ctr.word.go(nat: Bool, +x: H.H, +k: String, +xs: List<&2, H.H>, +cr: W.Cr, +adt: H.H, +word: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match nat:
    case True{}:
      ctr.nat.end(np.go(4294967295n, NpGo{x, 0n, sc, ms}), Maybe.default(&2, Cb.Lay, word, Cb.BOX()), adt, js, vs)
    case False{}:
      +bk = bk.of(ms)
      +ax = Cb.adt.xs(adt)
      +flds = Cb.ctr.flds(bk, k, xs)
      +doms = Cb.ctr.doms(bk, cr, Some{ax})
      M{Each{flds, Nil{}, doms, E.sc.rest(sc), Nil{}} <> CtrWord{k, adt.k(adt), List.head(&2, H.H, ax), word} <> js, vs, sc, ms}

def ctr.node.lay(box: Bool, +k: String, +pos: Cb.Lay, +ms: E.EmSt) -> E.LayM:
  match box:
    case True{}:
      +nr = Ca.es.node(E.emst.es(ms), k)
      E.LayM{Ca.layes.l(nr), E.emst.set.es(ms, Ca.layes.es(nr))}
    case False{}:
      E.LayM{pos, ms}

def ctr.node.hit(m: Maybe<&2, E.Val>, +k: String, +xs: List<&2, H.H>, +cr: W.Cr, +adt: H.H, +pos: Cb.Lay, +key: String, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match m:
    case Some{v}:
      M{js, MvV{v} <> vs, sc, ms}
    case None{}:
      +lr = ctr.node.lay(Cb.lay.is_box(pos), k, pos, ms)
      +lay = E.laym.l(lr)
      +bk = bk.of(ms)
      +flds = Cb.ctr.flds(bk, k, xs)
      +doms = Cb.ctr.doms(bk, cr, Some{Cb.adt.xs(adt)})
      M{Each{flds, Cb.lay.arm.of(Cb.lay.ar(lay), k), doms, E.sc.rest(sc), Nil{}} <> CtrNode{k, lay, pos, key} <> js, vs, sc, E.laym.ms(lr)}

def ctr.heat(had: Bool, +d: String, +k: String, +cr: W.Cr, +adt: H.H, es: Ca.Es) -> Ca.Es:
  match had:
    case True{}:
      es
    case False{}:
      Ca.fact.when(es, "ctr", k, Ca.WhCtr{d, cr, Cb.adt.xs(adt)})

def lay.or(at: Maybe<&2, Cb.Lay>, +adt: H.H, +ms: E.EmSt) -> E.LayM:
  match at:
    case Some{l}:
      E.LayM{l, ms}
    case None{}:
      lay.of(ms, Some{adt})

def ctr.node.go(+x: H.H, +k: String, +xs: List<&2, H.H>, +cr: W.Cr, +adt: H.H, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +d = E.sc.def(sc)
  +hot = "ctr " ++ d ++ " " ++ k ++ " " ++ K.tkey([adt])
  +hi = Ca.es.heat.ins(E.emst.es(ms), hot)
  +ms1 = E.emst.set.es(ms, ctr.heat(Ca.bes.z(hi), d, k, cr, adt, Ca.bes.es(hi)))
  +pr = lay.or(at, adt, ms1)
  +pos = E.laym.l(pr)
  +fk = F.fold.key(x)
  +key = Bool.pick(String, Cb.same.key.bad(fk), "", U32.show(Cb.lay.id(pos)) ++ " " ++ fk)
  ctr.node.hit(const.get(E.laym.ms(pr), key), k, xs, cr, adt, pos, key, js, vs, sc, E.laym.ms(pr))

def ctr.go3(word: Maybe<&2, Cb.Lay>, arr: Bool, +x: H.H, +k: String, +xs: List<&2, H.H>, +cr: W.Cr, +adt: H.H, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match word arr:
    case None{} False{}:
      ctr.node.go(x, k, xs, cr, adt, at, js, vs, sc, ms)
    case w _:
      ctr.word.go(String.eq(adt.k(adt), "Nat"), x, k, xs, cr, adt, w, js, vs, sc, ms)

def ctr.go2(u: Maybe<&2, U32>, +x: H.H, +k: String, +xs: List<&2, H.H>, +cr: W.Cr, +adt: H.H, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match u:
    case Some{n}:
      M{js, MvV{E.val.new([U32.show(n) ++ "ull"], Cb.W32(), Nil{}, True{})} <> vs, sc, ms}
    case None{}:
      +ak = adt.k(adt)
      ctr.go3(Cb.word.lay(ak), String.eq(ak, "Array"), x, k, xs, cr, adt, at, js, vs, sc, ms)

def arr.el.chk(z: Bool, +ax: List<&2, H.H>, +ms: E.EmSt) -> E.EmSt:
  match z:
    case True{}:
      +er = Ca.es.el(E.emst.es(ms), Maybe.default(&2, H.H, List.head(&2, H.H, ax), H.HEfq{C.NoSp{}}))
      E.emst.set.es(ms, Ca.layes.es(er))
    case False{}:
      ms

def ctr.go1(outside: Bool, +x: H.H, +k: String, +xs: List<&2, H.H>, +cr: W.Cr, +f: String, ty: Maybe<&2, H.H>, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match outside:
    case True{}:
      die("a constructor outside a datatype", sc, ms, vs)
    case False{}:
      +A = Maybe.default(&2, H.H, ty, H.HAdt{f, Nil{}, Nil{}, C.NoSp{}})
      +adt = Maybe.default(&2, H.H, Cb.ty.adt(bk.of(ms), Some{A}), H.HEfq{C.NoSp{}})
      +ak = adt.k(adt)
      +ms1 = arr.el.chk(String.eq(ak, "Array"), Cb.adt.xs(adt), ms)
      +u = Bool.pick(Maybe<&2, U32>, Bool.or(String.eq(ak, "U32"), String.eq(ak, "F32")), u32.of(x, ak), None{})
      ctr.go2(u, x, k, xs, cr, adt, at, js, vs, sc, ms1)

def ctr.go(+x: H.H, +k: String, +xs: List<&2, H.H>, +ty: Maybe<&2, H.H>, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +bk = bk.of(ms)
  +crm = Cb.bk.cr(bk, k)
  +f = cr.f(crm)
  +outside = Bool.and(Maybe.is_none(&2, H.H, ty), U32.is_gt(td.n(Cb.bk.td(bk, f)), 0))
  ctr.go1(outside, x, k, xs, cr.or(crm), f, ty, at, js, vs, sc, ms)

# emit_expr
# ---------

# a def's call: an intrinsic, a datatype (erased: zero), a foreign def's
# closure, or a law (die)
def x.td(t: W.Td, +k: String, +ck: Cb.Sp, +ty: Maybe<&2, H.H>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match t:
    case W.TdAdt{n, g, T, c, b}:
      emit.zero(ms, ty, js, vs, sc)
    case W.TdDef{n, x, T, v, b, u, True{}, l, rs}:
      +fr = F.ms.fid(ms, k)
      +args = Cb.sp.args(ck)
      M{Each{args, boxes(args), Nil{}, E.sc.rest(sc), Nil{}} <> FfiClo{E.sm.s(fr)} <> js, vs, sc, E.sm.ms(fr)}
    case _:
      die("a live call into the law " ++ S.name.key(k), sc, ms, vs)

def x.ref.at(intr: Bool, +k: String, +ck: Cb.Sp, +ty: Maybe<&2, H.H>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match intr:
    case True{}:
      M{Each{Cb.sp.args(ck), Nil{}, Nil{}, E.sc.rest(sc), Nil{}} <> IntrFin{k, ck, ty} <> js, vs, sc, ms}
    case False{}:
      x.td(Cb.bk.td(bk.of(ms), k), k, ck, ty, js, vs, sc, ms)
def x.ref(+ck: Cb.Sp, +ty: Maybe<&2, H.H>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +g = Cb.sp.t(ck)
  +k = F.ref.k(g)
  +bk = bk.of(ms)
  x.ref.at(F.intr.has(bk, g), k, ck, ty, js, vs, sc, ms)

def x.eta(m: Maybe<&2, H.H>, +ck: Cb.Sp, +ty: Maybe<&2, H.H>, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match m:
    case Some{y}:
      M{XGo{y, ty, at} <> js, vs, sc, ms}
    case None{}:
      x.ref(ck, ty, js, vs, sc, ms)

def x.call.at(flat: Bool, +x: H.H, +ck: Cb.Sp, +ty: Maybe<&2, H.H>, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match flat:
    case True{}:
      M{ArgsGo{ck, False{}, False{}} <> SpinFin{ck} <> js, vs, sc, ms}
    case False{}:
      +er = Ca.es.call.eta(E.emst.es(ms), x)
      +head = Bool.and(Bool.not(F.is.ref(Cb.sp.t(ck))), List.is_empty(&2, H.H, Cb.sp.args(ck)))
      +m = Maybe.or(&2, H.H, Ca.mhes.m(er), Bool.pick(Maybe<&2, H.H>, head, Some{Cb.sp.h(ck)}, None{}))
      x.eta(m, ck, ty, at, js, vs, sc, E.emst.set.es(ms, Ca.mhes.es(er)))

def x.call(+x: H.H, +ty: Maybe<&2, H.H>, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +sr = Ca.es.spine(E.emst.es(ms), x)
  +fr = Ca.flat.call(Ca.spes.es(sr), x)
  x.call.at(Ca.bes.z(fr), x, Ca.spes.sp(sr), ty, at, js, vs, sc, E.emst.set.es(ms, Ca.bes.es(fr)))

def x.refold(r: RfR, +x: H.H, +ty: Maybe<&2, H.H>, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>) -> M:
  match r:
    case RfR{Some{got}, sc, ms}:
      M{XGo{got, ty, at} <> js, vs, sc, ms}
    case RfR{None{}, sc, ms}:
      x.call(x, ty, at, js, vs, sc, ms)

def first.k(bs: List<&2, H.HB>) -> String:
  match bs:
    case Con{H.HB{k, i, q, v}, r}:
      k
    case Nil{}:
      ""

def first.v(bs: List<&2, H.HB>) -> H.H:
  match bs:
    case Con{H.HB{k, i, q, v}, r}:
      v
    case Nil{}:
      H.HEfq{C.NoSp{}}

def let.live0(+on: List<&2, Bool>) -> Bool:
  Maybe.default(&2, Bool, List.head(&2, Bool, on), False{})

def let.v0(t: H.H) -> H.H:
  match t:
    case H.HLet{bs, cl, s}:
      first.v(bs)
    case _:
      H.HEfq{C.NoSp{}}

def let.k0(t: H.H) -> String:
  match t:
    case H.HLet{bs, cl, s}:
      first.k(bs)
    case _:
      ""

def let.n(t: H.H) -> Nat:
  match t:
    case H.HLet{bs, cl, s}:
      List.length(&2, H.HB, bs)
    case _:
      0n

# emit_expr's Lam: a closure, or (its parameter dead) its body on DUMMY
def x.lam(live: Bool, +t: H.H, +ty: Maybe<&2, H.H>, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match live:
    case True{}:
      M{CloGo{t, ty} <> js, vs, sc, ms}
    case False{}:
      +real = real.of(ms)
      M{XGo{Ca.term.apply1(real, t, Cb.DUMMY()), Some{to.B(real, ty.all(ms, ty), Cb.DUMMY())}, at} <> js, vs, sc, ms}

# emit_expr's Let: its first binding bound (if live), then its body
def x.let(live: Bool, +x: H.H, +o: Cb.Op, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match live:
    case False{}:
      M{XGo{Cb.op.b(o), None{}, at} <> js, vs, sc, ms}
    case True{}:
      +rest0 = E.sc.rest(sc)
      +b = Cb.op.b(o)
      +p = Maybe.default(&2, H.H, List.head(&2, H.H, Cb.op.ps(o)), Cb.DUMMY())
      +v0 = let.v0(x)
      M{XGo{v0, None{}, None{}} <> LetBind{let.k0(x), p, b, Cb.ty.or(Cb.ty.ann(v0))} <> Rest{rest0} <> XGo{b, None{}, at} <> js, vs, sc.rest.set(sc, b <> rest0), ms}

def x.at(x: H.H, +ty: Maybe<&2, H.H>, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match x:
    case H.HVar{k, i, s}:
      +r = E.bind.pop(sc, ms, H.HVar{k, i, s}, at)
      M{js, MvV{E.vsc.v(r)} <> vs, E.vsc.sc(r), E.vsc.ms(r)}
    case H.HApp{f, a, s}:
      +t : H.H = H.HApp{f, a, s}
      x.refold(refold(sc, ms, t), t, ty, at, js, vs)
    case H.HRef{k, s, b}:
      +t : H.H = H.HRef{k, s, b}
      x.refold(refold(sc, ms, t), t, ty, at, js, vs)
    case H.HCtr{+k, +xs, +s}:
      ctr.go(H.HCtr{k, xs, s}, k, xs, ty, at, js, vs, sc, ms)
    case H.HLet{+bs, +cl, +s}:
      +t : H.H = H.HLet{bs, cl, s}
      +o = Ca.es.open(E.emst.es(ms), t)
      +ll = Ca.es.let.live(Ca.opes.es(o), t)
      x.let(let.live0(Ca.lles.on(ll)), t, Ca.opes.op(o), at, js, vs, sc, E.emst.set.es(ms, Ca.lles.es(ll)))
    case H.HLam{+k, +i, +cl, +s, +q}:
      +t : H.H = H.HLam{k, i, cl, s, q}
      x.lam(fun.live(ms, t, ty), t, ty, at, js, vs, sc, ms)
    case H.HMat{k, h, m, s}:
      M{CloGo{H.HMat{k, h, m, s}, ty} <> js, vs, sc, ms}
    case H.HEfq{s}:
      M{CloGo{H.HEfq{s}, ty} <> js, vs, sc, ms}
    case _:
      emit.zero(ms, ty, js, vs, sc)

def x.peeled(r: H.H & Maybe<&2, H.H>, +at: Maybe<&2, Cb.Lay>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  (x, ty) = r
  x.at(x, ty, at, js, vs, sc, ms)

# emit_body
# ---------

def is.let(t: H.H) -> Bool:
  match t:
    case H.HLet{bs, cl, s}:
      True{}
    case _:
      False{}

def is.lam(t: H.H) -> Bool:
  match t:
    case H.HLam{k, i, cl, s, q}:
      True{}
    case _:
      False{}

def dst.lay(+dst: Maybe<&2, E.Val>, +sc: E.Sc) -> Cb.Lay:
  match dst:
    case Some{v}:
      E.val.lay(v)
    case None{}:
      E.seg.ret(E.sc.seg(sc))

# the cut: Let r = x : ty in r
def b.cut(cut: Bool, +x: H.H, +ck: Cb.Sp, +k: String, +ty: Maybe<&2, H.H>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match cut:
    case True{}:
      +pr = Ca.es.probe("r", E.emst.es(ms))
      +p = Ca.hes.h(pr)
      +lr = Ca.es.let.open(Ca.hes.es(pr), [p], [H.HAnn{x, Cb.ty.or(ty), C.NoSp{}}], p, [C.QM{}])
      M{BGo{Ca.hes.h(lr), ty, Nil{}, dst} <> js, vs, sc, E.emst.set.es(ms, Ca.hes.es(lr))}
    case False{}:
      M{ArgsGo{ck, True{}, False{}} <> JumpTo{k, Cb.sp.b(ck)} <> js, vs, sc, ms}

def b.flat(flat: Bool, +ck: Cb.Sp, +k: String, +h: H.H, +T: H.H, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match flat:
    case True{}:
      M{ArgsGo{ck, False{}, False{}} <> SpinFin{ck} <> PutV{dst} <> js, vs, sc, ms}
    case False{}:
      M{ArgsGo{ck, True{}, False{}} <> Inline{k, h, T, dst} <> js, vs, sc, ms}

def b.call3(inl: Bool, +x: H.H, +ck: Cb.Sp, +k: String, +f: Cb.Fn, +T: H.H, +ty: Maybe<&2, H.H>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match inl:
    case True{}:
      +fr = Ca.flat.of(E.emst.es(ms), k)
      b.flat(Ca.bes.z(fr), ck, k, Cb.fn.h(f), T, dst, js, vs, sc, E.emst.set.es(ms, Ca.bes.es(fr)))
    case False{}:
      +sret = E.seg.ret(E.sc.seg(sc))
      +ret = Cb.fn.ret(f)
      +cut = Bool.and(Bool.not(Cb.lay.eq(sret, ret)), Bool.or(Cb.lay.am(sret), Cb.lay.am(ret)))
      b.cut(cut, x, ck, k, ty, dst, js, vs, sc, ms)

def b.call2(other: Bool, +once: Bool, +x: H.H, +ck: Cb.Sp, +k: String, +f: Cb.Fn, +T: H.H, +ty: Maybe<&2, H.H>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match other:
    case True{}:
      +fc = Ca.flat.call(E.emst.es(ms), x)
      +inl = Bool.or(Ca.bes.z(fc), Bool.and(Maybe.is_none(&2, E.Val, dst), once))
      b.call3(inl, x, ck, k, f, T, ty, dst, js, vs, sc, E.emst.set.es(ms, Ca.bes.es(fc)))
    case False{}:
      b.call3(False{}, x, ck, k, f, T, ty, dst, js, vs, sc, ms)

def b.call(km: Maybe<&2, String>, +x: H.H, +ck: Cb.Sp, +ty: Maybe<&2, H.H>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match km:
    case None{}:
      M{XGo{x, ty, Some{dst.lay(dst, sc)}} <> PutV{dst} <> js, vs, sc, ms}
    case Some{+k}:
      +fr = Ca.es.fun(E.emst.es(ms), k)
      +f = Ca.fnes.f(fr)
      +ms1 = E.emst.set.es(ms, Ca.fnes.es(fr))
      +tdk = Cb.bk.td(bk.of(ms1), k)
      +sret = E.seg.ret(E.sc.seg(sc))
      +once = Bool.and(Bool.and(U32.is_eq(Ca.es.site(E.emst.es(ms1), k), 1), Bool.not(Cb.sp.b(ck))), Bool.and(Bool.not(Cb.td.foreign(tdk)), Bool.or(Bool.not(Cb.lay.is_box(Cb.fn.ret(f))), Cb.lay.is_box(sret))))
      +other = Bool.not(String.eq(E.seg.def(E.sc.seg(sc)), k))
      b.call2(other, once, x, ck, k, f, F.td.T(tdk), ty, dst, js, vs, sc, ms1)

def b.other(empty: Bool, +x: H.H, +ty: Maybe<&2, H.H>, +args: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match empty:
    case False{}:
      +er = Ca.es.eta(E.emst.es(ms), x, Cb.ty.or(ty), 1)
      M{BGo{Ca.hes.h(er), ty, args, dst} <> js, vs, sc, E.emst.set.es(ms, Ca.hes.es(er))}
    case True{}:
      +sc0 = sc.rest.set(sc, Nil{})
      +sr = Ca.es.spine(E.emst.es(ms), x)
      +ck = Ca.spes.sp(sr)
      b.call(Cb.sp.k(ck), x, ck, ty, dst, js, vs, sc0, E.emst.set.es(ms, Ca.spes.es(sr)))

def b.let.seq(+x: H.H, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +or = Ca.es.open(E.emst.es(ms), x)
  +o = Ca.opes.op(or)
  +b = Cb.op.b(o)
  +p = Maybe.default(&2, H.H, List.head(&2, H.H, Cb.op.ps(o)), Cb.DUMMY())
  +v0 = let.v0(x)
  +rest0 = E.sc.rest(sc)
  M{XGo{v0, None{}, None{}} <> LetBind{let.k0(x), p, b, Cb.ty.or(Cb.ty.ann(v0))} <> Rest{rest0} <> Dead{[b]} <> BGo{b, None{}, Nil{}, dst} <> js, vs, sc.rest.set(sc, [b]), E.emst.set.es(ms, Ca.opes.es(or))}

def b.let.fc(flat: Bool, +x: H.H, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match flat:
    case True{}:
      b.let.seq(x, dst, js, vs, sc, ms)
    case False{}:
      M{ForkGo{x} <> js, vs, sc, ms}

def b.let.k(km: Maybe<&2, String>, +x: H.H, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match km:
    case None{}:
      b.let.seq(x, dst, js, vs, sc, ms)
    case Some{k}:
      +fc = Ca.flat.call(E.emst.es(ms), let.v0(x))
      b.let.fc(Ca.bes.z(fc), x, dst, js, vs, sc, E.emst.set.es(ms, Ca.bes.es(fc)))

def b.let(many: Bool, +x: H.H, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match many:
    case True{}:
      M{ForkGo{x} <> js, vs, sc, ms}
    case False{}:
      +sr = Ca.es.spine(E.emst.es(ms), let.v0(x))
      b.let.k(Cb.sp.k(Ca.spes.sp(sr)), x, dst, js, vs, sc, E.emst.set.es(ms, Ca.spes.es(sr)))

def b.lam(none: Bool, +x: H.H, +k: String, +i: U32, +all: Cb.To, +args: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match none:
    case True{}:
      +real = real.of(ms)
      +t : H.H = H.HVar{k, Cb.lam.i0(i), C.NoSp{}}
      M{BGo{Ca.term.apply1(real, x, t), Some{to.B(real, all, t)}, args, dst} <> js, vs, sc, ms}
    case False{}:
      +or = Ca.es.open(E.emst.es(ms), x)
      +o = Ca.opes.op(or)
      +ms1 = E.emst.set.es(ms, Ca.opes.es(or))
      +A = to.A(all)
      +a0 = Maybe.default(&2, E.Val, List.head(&2, E.Val, args), E.val.new(Nil{}, Cb.BOX(), Nil{}, False{}))
      +lr = E.lay.at(ms1, Some{A}, a0)
      +at = E.laym.l(lr)
      +lay = Bool.pick(Cb.Lay, E.lay.lazy(a0, at), Cb.BOX(), at)
      +vt = E.val.to(sc, E.laym.ms(lr), a0, lay)
      +vh = E.val.hold(E.vsc.sc(vt), E.vsc.ms(vt), E.vsc.v(vt), k)
      +p = Maybe.default(&2, H.H, List.head(&2, H.H, Cb.op.ps(o)), Cb.DUMMY())
      +bu = E.bind.uses(E.vsc.sc(vh), E.vsc.ms(vh), p, E.vsc.v(vh), [Cb.op.b(o)], A)
      M{BGo{Cb.op.b(o), Some{to.B(real.of(ms), all, Cb.DUMMY())}, List.tail(&2, E.Val, args), dst} <> js, vs, E.scm.sc(bu), E.scm.ms(bu)}

def b.s3(x: H.H, +ty: Maybe<&2, H.H>, +args: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match x:
    case H.HLam{+k, +i, +cl, +s, +q}:
      +all = ty.all(ms, ty)
      b.lam(q.none(to.q(all)), H.HLam{k, i, cl, s, q}, k, i, all, args, dst, js, vs, sc, ms)
    case H.HMat{k, h, m, s}:
      M{MatGo{H.HMat{k, h, m, s}, ty, args, dst} <> js, vs, sc, ms}
    case H.HEfq{s}:
      M{MatGo{H.HEfq{s}, ty, args, dst} <> js, vs, sc, ms}
    case H.HLet{+bs, +cl, +s}:
      +t : H.H = H.HLet{bs, cl, s}
      b.let(Nat.is_ge(List.length(&2, H.HB, bs), 2n), t, dst, js, vs, sc, ms)
    case y:
      b.other(List.is_empty(&2, E.Val, args), y, ty, args, dst, js, vs, sc, ms)

def b.s2a(ch: Bool, +l: H.H, +x: H.H, +ty: Maybe<&2, H.H>, +args: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match ch:
    case True{}:
      M{BGo{l, ty, args, dst} <> js, vs, sc, ms}
    case False{}:
      b.s3(x, ty, args, dst, js, vs, sc, ms)

def b.s2(z: Bool, +x: H.H, +ty: Maybe<&2, H.H>, +args: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match z:
    case True{}:
      +ar = Ca.anf(x, ty, E.emst.es(ms))
      b.s2a(Ca.hes.ch(ar), Ca.hes.h(ar), x, ty, args, dst, js, vs, sc, E.emst.set.es(ms, Ca.hes.es(ar)))
    case False{}:
      b.s3(x, ty, args, dst, js, vs, sc, ms)

def b.s1(z: Bool, +x: H.H, +ty: Maybe<&2, H.H>, +args: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match z:
    case True{}:
      M{CloGo{x, ty} <> PutV{dst} <> js, vs, sc, ms}
    case False{}:
      +empty = List.is_empty(&2, E.Val, args)
      b.s2(Bool.or(is.let(x), Bool.and(empty, Bool.not(is.lam(x)))), x, ty, args, dst, js, vs, sc, ms)

def b.peeled(r: H.H & Maybe<&2, H.H>, +args: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  (+x, +ty) = r
  b.s1(Bool.and(List.is_empty(&2, E.Val, args), fun.live(ms, x, ty)), x, ty, args, dst, js, vs, sc, ms)

# emit_args's steps
# -----------------

def args.go(+ck: Cb.Sp, +jump: Bool, +fork: Bool, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +k = Maybe.default(&2, String, Cb.sp.k(ck), "")
  +fr = Ca.es.fun(E.emst.es(ms), k)
  +lays = Cb.fn.lays.of(Ca.fnes.f(fr))
  +br = Ca.brw.of(Ca.fnes.es(fr), k)
  +es = args.facts(Cb.sp.all(ck), k, 0, E.sc.def(sc), Ca.bses.es(br))
  +xs = Cb.sp.xs(ck)
  +ss = strip.all(xs)
  M{Args{ck, jump, fork, lays, Ca.bses.zs(br), xs, ss, vars.of(ss), lays, Nil{}, E.sc.rest(sc)} <> js, vs, sc, E.emst.set.es(ms, es)}

def args.fin(+ck: Cb.Sp, +jump: Bool, +fork: Bool, +lays: List<&2, Cb.Lay>, +bw: List<&2, Bool>, acc: List<&2, Maybe<&2, E.Val>>, +rest: List<&2, H.H>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +sc0 = sc.rest.set(sc, rest)
  +ss = strip.all(Cb.sp.xs(ck))
  +v2 = List.reverse(&2, Maybe<&2, E.Val>, acc)
  +pr = args.pop(ss, lays, v2, pop.flags(v2, bw), sc0, ms, Nil{})
  +k = Maybe.default(&2, String, Cb.sp.k(ck), "")
  +or = args.own(ss, mvr.vs(pr), lays, bw, k, 0, jump, fork, vars.of(ss), mvr.sc(pr), mvr.ms(pr), Nil{})
  M{js, MvVs{E.vssc.vs(or)} <> vs, E.vssc.sc(or), E.vssc.ms(or)}

def args.at(var: Bool, +a: H.H, +ck: Cb.Sp, +jump: Bool, +fork: Bool, +lays: List<&2, Cb.Lay>, +bw: List<&2, Bool>, +xr: List<&2, H.H>, +sr: List<&2, H.H>, +vr: List<&2, H.H>, +ls: List<&2, Cb.Lay>, +acc: List<&2, Maybe<&2, E.Val>>, +rest: List<&2, H.H>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match var:
    case True{}:
      M{Args{ck, jump, fork, lays, bw, xr, sr, vr, lay.tail(ls), None{} <> acc, rest} <> js, vs, sc, ms}
    case False{}:
      +rs = List.append(&2, H.H, nonvars.of(sr), List.append(&2, H.H, vr, rest))
      M{XGo{a, None{}, lay.head(ls)} <> ArgsPop{ck, jump, fork, lays, bw, xr, sr, vr, lay.tail(ls), acc, rest} <> js, vs, sc.rest.set(sc, rs), ms}

# emit_each's step
def each.at(xs: List<&2, H.H>, +ats: List<&2, Cb.Lay>, +tys: List<&2, H.H>, +rest: List<&2, H.H>, acc: List<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match xs:
    case Nil{}:
      M{js, MvVs{List.reverse(&2, E.Val, acc)} <> vs, sc.rest.set(sc, rest), ms}
    case Con{x, +xr}:
      M{XGo{x, h.head(tys), lay.head(ats)} <> EachPop{xr, lay.tail(ats), h.tail(tys), rest, acc} <> js, vs, sc.rest.set(sc, List.append(&2, H.H, xr, rest)), ms}

def jump.to(+k: String, +bang: Bool, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +ws = val.ws.all(mv.vs(vs))
  +r = F.emit.jump(E.spare.flush(sc), ms, ws, k, bang)
  M{js, mv.tail(vs), E.scm.sc(r), E.scm.ms(r)}

def put.v(+dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +r = F.emit.put(sc, ms, dst, mv.v(vs))
  M{js, mv.tail(vs), E.scm.sc(r), E.scm.ms(r)}

# Rows and tables
# ---------------
# emit_row, row_term, row_val, emit_tab, mat_rows (comp.ts L2496-2546,
# L954-1001)

# row_term's lambdas: each opened, its body stripped
type Rl is Data:
  RlGo{s: H.H, ms: E.EmSt}
  RlEnd{s: H.H, ms: E.EmSt}

def rl.at(s: H.H, +ms: E.EmSt) -> Rl:
  match s:
    case H.HLam{+k, +i, +cl, +sp, +q}:
      +or = Ca.es.open(E.emst.es(ms), H.HLam{k, i, cl, sp, q})
      RlGo{Cb.cf.strip(Cb.op.b(Ca.opes.op(or))), E.emst.set.es(ms, Ca.opes.es(or))}
    case s2:
      RlEnd{s2, ms}

def rl.go(fuel: Nat, r: Rl) -> Rl:
  match fuel r:
    case 0n _:
      r
    case 1n+f RlGo{s, ms}:
      rl.go(f, rl.at(s, ms))
    case _ r2:
      r2

def rl.s(+r: Rl) -> H.H:
  match r:
    case RlGo{s, ms}:
      s
    case RlEnd{s, ms}:
      s

def rl.ms(+r: Rl) -> E.EmSt:
  match r:
    case RlGo{s, ms}:
      ms
    case RlEnd{s, ms}:
      ms

def fo.or(o: F.Fo, s: H.H) -> H.H:
  match o:
    case F.FoNew{h}:
      h
    case _:
      s

# row_term: past its lambdas, folded
def row.term(+ms: E.EmSt, t: H.H) -> F.HM:
  +r = rl.go(4294967295n, RlGo{Cb.cf.strip(t), ms})
  +s = rl.s(r)
  +fo = F.emit.fold(rl.ms(r), s)
  F.HM{fo.or(F.fom.o(fo), s), F.fom.ms(fo)}

# Bend.term_strip's nat_peel's count (no refold)
def natv.at(fuel: Nat, s: H.H, +n: Nat) -> Nat:
  match fuel s:
    case 0n _:
      n
    case 1n+f H.HCtr{+k, xs, sp}:
      Bool.pick(Nat, String.eq(k, "Succ"), natv.at(f, H.h.strip(Maybe.default(&2, H.H, List.last(&2, H.H, xs), H.HEfq{C.NoSp{}})), Nat.add(n, 1n)), n)
    case _ H.HNat{v, sp}:
      Nat.add(n, U32.to_nat(v))
    case _ H.HBig{v, sp}:
      Nat.add(n, v)
    case _ _:
      n

# row_val of a constant: its word, Nat or Bool
def ctr.name(c: H.H) -> String:
  match c:
    case H.HCtr{k, x, s}:
      k
    case _:
      ""
def row.const.at(u: Maybe<&2, U32>, +k: String, +c: H.H) -> Ca.Cell:
  match u:
    case Some{+n}:
      Bool.pick(Ca.Cell, String.eq(k, "F32"), Ca.CellF{n}, Ca.CellU{n})
    case None{}:
      Bool.pick(Ca.Cell, String.eq(k, "Nat"), Ca.CellN{natv.at(4294967295n, H.h.strip(c), 0n)}, Bool.pick(Ca.Cell, String.eq(k, "Bool"), Ca.CellB{String.eq(F.ref.k(H.HRef{ctr.name(c), C.NoSp{}, False{}}), "True")}, Ca.CellNo{}))
def row.const(+k: String, +c: H.H) -> Ca.Cell:
  +u = Bool.pick(Maybe<&2, U32>, Bool.or(String.eq(k, "U32"), String.eq(k, "F32")), u32.of(c, k), None{})
  row.const.at(u, k, c)

# a row's value: a constant, or an intrinsic over values
type Ri is Data:
  RiC{c: Ca.Cell}
  RiOp{k: String, xs: List<&2, H.H>}

type RiM is Data:
  RiM{i: Ri, ms: E.EmSt}

def ri.xs(+i: Ri) -> List<&2, H.H>:
  match i:
    case RiOp{k, xs}:
      xs
    case RiC{c}:
      Nil{}

def ri.cell(+bk: Cb.Bk, i: Ri, xs: List<&2, Ca.Cell>) -> Ca.Cell:
  match i:
    case RiC{c}:
      c
    case RiOp{k, ys}:
      Ca.row.op(bk, k, xs)

def ty.k(+ms: E.EmSt, ty: Maybe<&2, H.H>) -> String:
  adt.k(Maybe.default(&2, H.H, Cb.ty.adt(bk.of(ms), ty), H.HEfq{C.NoSp{}}))

def ri.of(c: Bool, +s: H.H, +ty: Maybe<&2, H.H>, +ms: E.EmSt) -> RiM:
  match c:
    case True{}:
      +cs = Cb.cf.strip(s)
      +k = Maybe.default(&2, String, Maybe.map(&2, H.H, String, t => ty.k(ms, Some{t}), ty), cr.f(Cb.bk.cr(bk.of(ms), ctr.name(cs))))
      RiM{RiC{row.const(k, cs)}, ms}
    case False{}:
      +sr = Ca.es.spine(E.emst.es(ms), s)
      +ck = Ca.spes.sp(sr)
      +g = Cb.sp.t(ck)
      RiM{RiOp{Bool.pick(String, F.intr.has(bk.of(ms), g), F.ref.k(g), ""), Cb.sp.args(ck)}, E.emst.set.es(ms, Ca.spes.es(sr))}

type CsM is Data:
  CsM{cs: List<&2, Ca.Cell>, ms: E.EmSt}

def csm.cs(+r: CsM) -> List<&2, Ca.Cell>:
  match r:
    case CsM{cs, ms}:
      cs

def csm.ms(+r: CsM) -> E.EmSt:
  match r:
    case CsM{cs, ms}:
      ms

def rim.i(+r: RiM) -> Ri:
  match r:
    case RiM{i, ms}:
      i

def rim.ms(+r: RiM) -> E.EmSt:
  match r:
    case RiM{i, ms}:
      ms

def row.term.if(termed: Bool, +ms: E.EmSt, t: H.H) -> F.HM:
  match termed:
    case True{}:
      F.HM{t, ms}
    case False{}:
      row.term(ms, t)

# row_val over a list of terms (args: row_term'd first, no type)
def row.vals(fuel: Nat, ts: List<&2, H.H>, +termed: Bool, +ty: Maybe<&2, H.H>, +ms: E.EmSt, acc: List<&2, Ca.Cell>) -> CsM:
  match fuel ts:
    case 0n _:
      CsM{List.reverse(&2, Ca.Cell, acc), ms}
    case _ Nil{}:
      CsM{List.reverse(&2, Ca.Cell, acc), ms}
    case 1n+(+f) Con{t, r}:
      +tr = row.term.if(termed, ms, t)
      +s = F.hm.h(tr)
      +im = ri.of(Cb.cf.const(s), s, ty, F.hm.ms(tr))
      +sub = row.vals(f, ri.xs(rim.i(im)), False{}, None{}, rim.ms(im), Nil{})
      +c = ri.cell(bk.of(csm.ms(sub)), rim.i(im), csm.cs(sub))
      row.vals(f, r, termed, ty, csm.ms(sub), c <> acc)

# emit_row: a word row's constant value, its decimal text
def cell.text(c: Ca.Cell) -> Maybe<&2, String>:
  match c:
    case Ca.CellU{u}:
      Some{U32.show(u)}
    case Ca.CellF{u}:
      Some{U32.show(u)}
    case Ca.CellN{n}:
      Some{Nat.show(n)}
    case _:
      None{}

type SoM is Data:
  SoM{s: Maybe<&2, String>, ms: E.EmSt}

def som.s(+r: SoM) -> Maybe<&2, String>:
  match r:
    case SoM{s, ms}:
      s

def som.ms(+r: SoM) -> E.EmSt:
  match r:
    case SoM{s, ms}:
      ms

def row.f32(z: Bool, +s: H.H, +ty: H.H, +ms: E.EmSt) -> SoM:
  match z:
    case True{}:
      SoM{Maybe.map(&2, U32, String, u => U32.show(u), u32.of(s, "F32")), ms}
    case False{}:
      +cs = row.vals(4294967295n, [s], True{}, Some{ty}, ms, Nil{})
      SoM{Maybe.bind(&2, Ca.Cell, String, List.head(&2, Ca.Cell, csm.cs(cs)), c => cell.text(c)), csm.ms(cs)}

def row.word(w: Maybe<&2, Cb.Lay>, +k: String, +t: H.H, +ty: H.H, +ms: E.EmSt) -> SoM:
  match w:
    case None{}:
      SoM{None{}, ms}
    case Some{l}:
      +tr = row.term(ms, t)
      +s = F.hm.h(tr)
      row.f32(Bool.and(String.eq(k, "F32"), Cb.cf.const(s)), s, ty, F.hm.ms(tr))

def emit.row(+ms: E.EmSt, t: H.H, +ty: H.H) -> SoM:
  +k = ty.k(ms, Some{ty})
  row.word(Cb.word.lay(k), k, t, ty, ms)

type SsM is Data:
  SsM{ss: List<&2, Maybe<&2, String>>, ms: E.EmSt}

def ssm.ss(+r: SsM) -> List<&2, Maybe<&2, String>>:
  match r:
    case SsM{ss, ms}:
      ss

def ssm.ms(+r: SsM) -> E.EmSt:
  match r:
    case SsM{ss, ms}:
      ms

def emit.rows(ts: List<&2, H.H>, +ty: H.H, +ms: E.EmSt, acc: List<&2, Maybe<&2, String>>) -> SsM:
  match ts:
    case Nil{}:
      SsM{List.reverse(&2, Maybe<&2, String>, acc), ms}
    case Con{t, r}:
      +o = emit.row(ms, t, ty)
      emit.rows(r, ty, som.ms(o), som.s(o) <> acc)

def all.some(xs: List<&2, Maybe<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match xs:
    case Nil{}:
      Some{Nil{}}
    case Con{None{}, r}:
      None{}
    case Con{Some{s}, r}:
      Maybe.map(&2, List<&2, String>, List<&2, String>, ys => s <> ys, all.some(r))

def ull.all(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      (x ++ "ull") <> ull.all(r)

def tab.at(m: Maybe<&2, List<&2, String>>, +s: String, +ms: E.EmSt) -> SoM:
  match m:
    case None{}:
      SoM{None{}, ms}
    case Some{+vs}:
      +ur = Ca.es.tab(E.emst.es(ms), str.join(", ", ull.all(vs)))
      +n = List.length(&2, String, vs)
      SoM{Some{"TAB_AT(TAB_" ++ U32.show(Ca.ues.u(ur)) ++ ", " ++ s ++ ", " ++ Nat.show(Nat.sub(n, 1n)) ++ ")"}, E.emst.set.es(ms, Ca.ues.es(ur))}

# emit_tab
def emit.tab(cells: Maybe<&2, List<&2, H.H>>, +ty: H.H, +s: String, +ms: E.EmSt) -> SoM:
  match cells:
    case None{}:
      SoM{None{}, ms}
    case Some{cs}:
      +rr = emit.rows(cs, ty, ms, Nil{})
      tab.at(all.some(ssm.ss(rr)), s, ssm.ms(rr))

# mat_rows
type MatR is Data:
  MatR{adt: H.H, ret: H.H, rows: Maybe<&2, List<&2, Ca.Row>>, cells: Maybe<&2, List<&2, H.H>>, ms: E.EmSt}

def rows.arms(rs: List<&2, Ca.Row>) -> List<&2, H.H>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Ca.Row{a, b, v, f}, r}:
      a <> rows.arms(r)

def rows.out(rs: List<&2, Ca.Row>) -> List<&2, H.H>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Ca.Row{a, +b, v, f}, r}:
      hh.cons.if(U32.is_lt(b, 32), a, rows.out(r))

# the hits' (value, arm) pairs, a later one over an earlier
def hits.get(rs: List<&2, Ca.Row>, +i: U32) -> Maybe<&2, H.H>:
  match rs:
    case Nil{}:
      None{}
    case Con{Ca.Row{a, +b, +v, f}, r}:
      +later = hits.get(r, i)
      Bool.pick(Maybe<&2, H.H>, Bool.and(Maybe.is_none(&2, H.H, later), Bool.and(U32.is_eq(b, 32), U32.is_eq(v, i))), Some{a}, later)

def hits.keys(rs: List<&2, Ca.Row>, +acc: Map<&2, Bool>) -> Map<&2, Bool>:
  match rs:
    case Nil{}:
      acc
    case Con{Ca.Row{a, +b, +v, f}, r}:
      hits.keys(r, Bool.pick(Map<&2, Bool>, U32.is_eq(b, 32), Map.set(&2, Bool, acc, U32.show(v), True{}), acc))

# Math.max(-1, ...hits) + 1, in Nat: a hit at 4294967295 makes it 2^32,
# which a U32 would wrap to 0
def hits.max(rs: List<&2, Ca.Row>, +m: Nat) -> Nat:
  match rs:
    case Nil{}:
      m
    case Con{Ca.Row{a, +b, +v, f}, r}:
      +vn = U32.to_nat(v)
      hits.max(r, Bool.pick(Nat, Bool.and(U32.is_eq(b, 32), Nat.is_ge(vn, m)), Nat.add(vn, 1n), m))

def opt.eq(a: Maybe<&2, String>, b: Maybe<&2, String>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{x} Some{y}:
      String.eq(x, y)
    case _ _:
      False{}

def all.eq(+x: Maybe<&2, String>, ys: List<&2, Maybe<&2, String>>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{y, r}:
      Bool.and(opt.eq(x, y), all.eq(x, r))

def all.same(xs: List<&2, Maybe<&2, String>>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+x, r}:
      all.eq(x, r)

def cells.of(n: Nat, +i: U32, +rs: List<&2, Ca.Row>, +d: H.H) -> List<&2, H.H>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Maybe.default(&2, H.H, hits.get(rs, i), d) <> cells.of(p, (i + 1 : U32), rs, d)
type CellsR is Data:
  CellsR{cells: Maybe<&2, List<&2, H.H>>, ms: E.EmSt}


# a match, not Bool.pick: both of a pick's sides are built, and the cells
# of a 2^32-long table must not be
def cells.if(ok: Bool, len: Nat, rs: List<&2, Ca.Row>, out: List<&2, H.H>) -> Maybe<&2, List<&2, H.H>>:
  match ok:
    case True{}:
      Some{cells.of(Nat.add(len, 1n), 0, rs, Maybe.default(&2, H.H, List.head(&2, H.H, out), H.HEfq{C.NoSp{}}))}
    case False{}:
      None{}

def mat.u32(+rs: List<&2, Ca.Row>, +ret: H.H, +ms: E.EmSt) -> CellsR:
  +out = rows.out(rs)
  +rr = emit.rows(out, ret, ms, Nil{})
  +len = hits.max(rs, 0n)
  +size = Map.size(&2, Bool, hits.keys(rs, Map.new(&2, Bool)))
  +ok = Bool.and(Nat.is_gt(Nat.add(size, size), len), all.same(ssm.ss(rr)))
  CellsR{cells.if(ok, len, rs, out), ssm.ms(rr)}

def cellsr.c(+r: CellsR) -> Maybe<&2, List<&2, H.H>>:
  match r:
    case CellsR{cells, ms}:
      cells

def cellsr.ms(+r: CellsR) -> E.EmSt:
  match r:
    case CellsR{cells, ms}:
      ms

def mat.lit.rows(u32: Bool, +adt: H.H, +ret: H.H, +rs: List<&2, Ca.Row>, +ms: E.EmSt) -> MatR:
  match u32:
    case False{}:
      MatR{adt, ret, Some{rs}, None{}, ms}
    case True{}:
      +cr = mat.u32(rs, ret, ms)
      MatR{adt, ret, Some{rs}, cellsr.c(cr), cellsr.ms(cr)}

def mat.word(word: Bool, +x: H.H, +adt: H.H, +ret: H.H, +self: H.H, +ms: E.EmSt) -> MatR:
  match word:
    case False{}:
      MatR{adt, ret, None{}, None{}, ms}
    case True{}:
      +ak = adt.k(adt)
      +rr = Ca.mat.lits(x, ak, self, E.emst.es(ms))
      mat.lit.rows(String.eq(ak, "U32"), adt, ret, Ca.rses.rows(rr), E.emst.set.es(ms, Ca.rses.es(rr)))

def is.w32(m: Maybe<&2, Cb.Lay>) -> Bool:
  match m:
    case Some{+l}:
      U32.is_eq(Cb.lay.id(l), Cb.lay.id(Cb.W32()))
    case None{}:
      False{}

def mat.nat.rows(nat: Bool, +x: H.H, +adt: H.H, +ret: H.H, +self: H.H, +ms: E.EmSt) -> MatR:
  match nat:
    case True{}:
      +rr = Ca.mat.nat(x, self, E.emst.es(ms))
      +rows = Ca.rses.rows(rr)
      MatR{adt, ret, Some{rows}, Some{rows.arms(rows)}, E.emst.set.es(ms, Ca.rses.es(rr))}
    case False{}:
      mat.word(is.w32(Cb.word.lay(adt.k(adt))), x, adt, ret, self, ms)

def mat.rows(+ms: E.EmSt, +x: H.H, ty: Maybe<&2, H.H>, +self: H.H) -> MatR:
  +all = ty.all(ms, ty)
  +adt = Maybe.default(&2, H.H, Cb.ty.adt(bk.of(ms), Some{to.A(all)}), H.HEfq{C.NoSp{}})
  +ms1 = arr.el.chk(String.eq(adt.k(adt), "Array"), Cb.adt.xs(adt), ms)
  +ret = to.B(real.of(ms1), all, Cb.DUMMY())
  mat.nat.rows(String.eq(adt.k(adt), "Nat"), x, adt, ret, self, ms1)

# emit_match
# ----------

def bits.ws(ks: List<&2, Cb.Ki>, +sw: String, +i: U32) -> List<&2, String>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, r}:
      ("((" ++ sw ++ " >> " ++ U32.show(i) ++ ") & 1)") <> bits.ws(r, sw, (i + 1 : U32))

def arm1.n(fuel: Nat, +v: E.Val) -> E.Val:
  match fuel:
    case 0n:
      v
    case 1n+f:
      arm1.n(f, Maybe.default(&2, E.Val, List.get(&2, E.Val, E.val.arm0(v), 1n), v))

def cx.sw(+cx: MatC) -> String:
  match cx:
    case MatC{sw, u, lay, w, ak, args, dst}:
      sw
def cx.u(+cx: MatC) -> E.Val:
  match cx:
    case MatC{sw, u, lay, w, ak, args, dst}:
      u
def cx.lay(+cx: MatC) -> Cb.Lay:
  match cx:
    case MatC{sw, u, lay, w, ak, args, dst}:
      lay
def cx.word(+cx: MatC) -> Bool:
  match cx:
    case MatC{sw, u, lay, w, ak, args, dst}:
      w
def cx.args(+cx: MatC) -> List<&2, E.Val>:
  match cx:
    case MatC{sw, u, lay, w, ak, args, dst}:
      args
def cx.dst(+cx: MatC) -> Maybe<&2, E.Val>:
  match cx:
    case MatC{sw, u, lay, w, ak, args, dst}:
      dst
def cx.ak(+cx: MatC) -> String:
  match cx:
    case MatC{sw, u, lay, w, ak, args, dst}:
      ak

def row.flds(word: Bool, +cx: MatC, +j: U32, +n: U32, +f: U32) -> List<&2, E.Val>:
  match word:
    case True{}:
      +sw = cx.sw(cx)
      +lay = cx.lay(cx)
      +l0 = Maybe.default(&2, Cb.Lay, List.head(&2, Cb.Lay, Cb.lay.arm.of(Cb.lay.ar(lay), cx.ak(cx))), Cb.BOX())
      +v = arm1.n(U32.to_nat(j), E.val.new(bits.ws(Cb.lay.ks(lay), sw, 0), l0, Nil{}, False{}))
      Bool.pick(List<&2, E.Val>, U32.is_eq(f, 1), [v], List.take(&2, E.Val, E.val.arm0(v), U32.to_nat(f)))
    case False{}:
      List.take(&2, E.Val, [E.val.new(["(" ++ cx.sw(cx) ++ " - " ++ U32.show(n) ++ ")"], cx.lay(cx), Nil{}, False{})], U32.to_nat(f))

def arr.flds(leaf: Bool, +sw: String, +el: Cb.Lay, +sc: E.Sc, +ms: E.EmSt) -> E.VsSc:
  match leaf:
    case True{}:
      +r = E.arr.leaf(sc, ms, sw, el)
      E.VsSc{[E.vsc.v(r)], E.vsc.sc(r), E.vsc.ms(r)}
    case False{}:
      +h = E.emit.hold(sc, ms, ["blk_half(e, " ++ sw ++ ", 0)", "blk_half(e, " ++ sw ++ ", 1)"], "h", Nil{})
      +ws = E.lssc.ss(h)
      E.VsSc{[E.val.new([Maybe.default(&2, String, List.head(&2, String, ws), "")], Cb.BOX(), Nil{}, False{}), E.val.new([Maybe.default(&2, String, List.get(&2, String, ws, 1n), "")], Cb.BOX(), Nil{}, False{})], E.lssc.sc(h), E.lssc.ms(h)}

# an arm's fields, read in its scope
def arm.flds(fk: Fk, +cx: MatC, +sc: E.Sc, +ms: E.EmSt) -> E.VsSc:
  match fk:
    case FkRow{j, n, f}:
      E.VsSc{row.flds(cx.word(cx), cx, j, n, f), sc, ms}
    case FkU{}:
      E.VsSc{[cx.u(cx)], sc, ms}
    case FkArr{leaf, el}:
      +ms1 = ms.own(ms, cx.u(cx), None{}, False{}, sc)
      arr.flds(leaf, cx.sw(cx), el, sc, ms1)
    case FkNode{k}:
      E.node.fields(sc, ms, cx.sw(cx), Maybe.default(&2, Maybe<&2, String>, List.head(&2, Maybe<&2, String>, E.val.rs(cx.u(cx))), None{}), k, True{})
    case FkArm{k}:
      E.VsSc{E.val.arm(cx.u(cx), k), sc, ms}

def lines.n(+sc: E.Sc) -> Nat:
  List.length(&2, String, E.seg.rev_lines(E.sc.seg(sc)))

# a match arm's run: the chain's head line and a tab (if more than one),
# its scope (the match's, as it was, on the segment as now), its dead
# bindings, its fields, its body; then ArmEnd
def ch.run(+a: ArmD, +r: List<&2, ArmD>, +i: Nat, +last: Nat, one: Bool, +at: Nat, +al: List<&2, Maybe<&2, String>>, +outer: E.Sc, +cx: MatC, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match a:
    case ArmD{+c, +h, fk}:
      match one:
        case True{}:
          +al0 = E.sc.set.seg(outer, E.sc.seg(sc))
          +bd = E.bind.dead(al0, ms, [h])
          +fs = arm.flds(fk, cx, E.scm.sc(bd), E.scm.ms(bd))
          M{BGo{h, None{}, List.append(&2, E.Val, E.vssc.vs(fs), cx.args(cx)), cx.dst(cx)} <> ArmEnd{r, Nat.add(i, 1n), last, True{}, at, lines.n(sc), al, outer, cx} <> js, vs, E.vssc.sc(fs), E.vssc.ms(fs)}
        case False{}:
          +sc1 = E.file.push(sc, [E.chain.head(i, last, c)])
          +n = lines.n(sc1)
          +sc2 = F.sc.tab.add(sc1, True{})
          +al0 = E.sc.set.seg(outer, E.sc.seg(sc2))
          +bd = E.bind.dead(al0, ms, [h])
          +fs = arm.flds(fk, cx, E.scm.sc(bd), E.scm.ms(bd))
          M{BGo{h, None{}, List.append(&2, E.Val, E.vssc.vs(fs), cx.args(cx)), cx.dst(cx)} <> ArmEnd{r, Nat.add(i, 1n), last, False{}, at, n, al, outer, cx} <> js, vs, E.vssc.sc(fs), E.vssc.ms(fs)}

# the lines a segment got since it had n
def lines.since(+sc: E.Sc, +n: Nat) -> List<&2, String>:
  +rl = E.seg.rev_lines(E.sc.seg(sc))
  List.reverse(&2, String, List.take(&2, String, rl, Nat.sub(List.length(&2, String, rl), n)))

def arm.end(+arms: List<&2, ArmD>, +i: Nat, +last: Nat, one: Bool, +at: Nat, +n: Nat, +al: List<&2, Maybe<&2, String>>, +outer: E.Sc, +cx: MatC, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match one:
    case True{}:
      +ms1 = F.sc.park(sc, ms)
      +al2 = E.spare.flush(F.sc.unpark(outer, sc, ms1))
      M{ChFin{True{}, at, al} <> js, vs, E.sc.set.seg(outer, E.sc.seg(al2)), ms1}
    case False{}:
      +ms1 = F.sc.park(sc, ms)
      +al2 = E.spare.flush(F.sc.unpark(outer, sc, ms1))
      +sc4 = F.sc.tab.add(al2, False{})
      +got = E.arm.alloc(lines.since(sc4, n))
      M{ChRun{arms, i, last, False{}, at, List.append(&2, Maybe<&2, String>, al, [got]), outer, cx} <> js, vs, E.sc.set.seg(outer, E.sc.seg(sc4)), ms1}

def al.one(xs: List<&2, Maybe<&2, String>>) -> Maybe<&2, String>:
  match xs:
    case Con{Some{+a}, r}:
      Bool.pick(Maybe<&2, String>, all.eq(Some{a}, r), Some{a}, None{})
    case _:
      None{}

def ch.hoist(m: Maybe<&2, String>, +at: Nat, +sc: E.Sc, +ms: E.EmSt) -> E.ScM:
  match m:
    case None{}:
      E.ScM{sc, ms}
    case Some{+a}:
      +nr = E.name.local(sc, ms, "nd")
      +nd = E.ssc.s(nr)
      +sc1 = E.ssc.sc(nr)
      +sg = E.sc.seg(sc1)
      +rl = E.seg.rev_lines(sg)
      +k = Nat.sub(List.length(&2, String, rl), at)
      +chain = List.reverse(&2, String, List.take(&2, String, rl, k))
      +decl = E.indent(E.seg.tab(sg)) ++ "u64 " ++ nd ++ " = " ++ a ++ ";"
      +nl = List.append(&2, String, List.reverse(&2, String, E.lines.replace(chain, a, nd)), [decl])
      E.ScM{E.sc.set.seg(sc1, E.seg.set.lines(sg, List.append(&2, String, nl, List.drop(&2, String, rl, k)))), E.ssc.ms(nr)}

def ch.fin(one: Bool, +at: Nat, +al: List<&2, Maybe<&2, String>>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match one:
    case True{}:
      M{js, vs, E.sc.set.spares(sc, Nil{}), ms}
    case False{}:
      +h = ch.hoist(al.one(al), at, E.file.push(sc, ["}"]), ms)
      M{js, vs, E.sc.set.spares(E.scm.sc(h), Nil{}), E.scm.ms(h)}

# the arms' conditions and fields, in comp.ts's order (cid_mac's names)
type ArmsM is Data:
  ArmsM{as: List<&2, ArmD>, ms: E.EmSt}

def armsm.as(+r: ArmsM) -> List<&2, ArmD>:
  match r:
    case ArmsM{as, ms}:
      as

def armsm.ms(+r: ArmsM) -> E.EmSt:
  match r:
    case ArmsM{as, ms}:
      ms

def rows.armd(rs: List<&2, Ca.Row>, +sw: String) -> List<&2, ArmD>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Ca.Row{a, +j, +n, f}, r}:
      ArmD{Ca.lits.cond(sw, j, n), a, FkRow{j, n, f}} <> rows.armd(r, sw)

def cid.is(+sw: String, +k: String, +ms: E.EmSt) -> E.SM:
  +cr = Ca.cid.mac(k, E.emst.es(ms))
  E.SM{"term_aux(" ++ sw ++ ") == " ++ Ca.ses.s(cr), E.emst.set.es(ms, Ca.ses.es(cr))}

def mat.ops(+sw: String, +ms: E.EmSt) -> E.SM:
  +a = cid.is(sw, "Emit", ms)
  +b = cid.is(sw, "Halt", E.sm.ms(a))
  +c = cid.is(sw, "Exit", E.sm.ms(b))
  E.SM{E.sm.s(a) ++ " || " ++ E.sm.s(b) ++ " || " ++ E.sm.s(c), E.sm.ms(c)}

type ArmdM is Data:
  ArmdM{a: ArmD, ms: E.EmSt}

def ctr.armd.box(box: Bool, +k: String, +h: H.H, +sw: String, +lay: Cb.Lay, +ms: E.EmSt) -> ArmdM:
  match box:
    case True{}:
      +c = cid.is(sw, k, ms)
      ArmdM{ArmD{E.sm.s(c), h, FkNode{k}}, E.sm.ms(c)}
    case False{}:
      ArmdM{ArmD{sw ++ " == " ++ U32.show(index.of(Cb.arms.names(Cb.lay.ar(lay)), k, 0)), h, FkArm{k}}, ms}

def ctr.armd.arr(arr: Bool, +k: String, +h: H.H, +sw: String, +lay: Cb.Lay, +ax: List<&2, H.H>, +ms: E.EmSt) -> ArmdM:
  match arr:
    case True{}:
      +er = Ca.es.el(E.emst.es(ms), Maybe.default(&2, H.H, List.head(&2, H.H, ax), H.HEfq{C.NoSp{}}))
      +el = Ca.layes.l(er)
      +leaf = String.eq(k, "ALeaf")
      ArmdM{ArmD{"blk_cls(" ++ sw ++ ") " ++ Bool.pick(String, leaf, "==", "!=") ++ " " ++ U32.show(E.lay.arr.lgs(el)), h, FkArr{leaf, el}}, E.emst.set.es(ms, Ca.layes.es(er))}
    case False{}:
      ctr.armd.box(Cb.lay.is_box(lay), k, h, sw, lay, ms)

def ctr.armd.at(dflt: Bool, wild: Bool, +k: String, +h: H.H, +sw: String, +lay: Cb.Lay, +ak: String, +ax: List<&2, H.H>, +ms: E.EmSt) -> ArmdM:
  match dflt wild:
    case True{} _:
      ArmdM{ArmD{"", h, FkU{}}, ms}
    case False{} True{}:
      +o = mat.ops(sw, ms)
      ArmdM{ArmD{E.sm.s(o), h, FkU{}}, E.sm.ms(o)}
    case False{} False{}:
      ctr.armd.arr(String.eq(ak, "Array"), k, h, sw, lay, ax, ms)
def ctr.armd(+k: String, +h: H.H, +sw: String, +lay: Cb.Lay, +ak: String, +ax: List<&2, H.H>, +ms: E.EmSt) -> ArmdM:
  +dflt = String.is_empty(k)
  +wild = String.eq(k, "_")
  ctr.armd.at(dflt, wild, k, h, sw, lay, ak, ax, ms)

def armd.fst(+r: ArmdM) -> ArmD:
  match r:
    case ArmdM{a, m}:
      a

def armd.snd(+r: ArmdM) -> E.EmSt:
  match r:
    case ArmdM{a, m}:
      m

def ctrs.armd(as: List<&2, Ca.Ma>, +sw: String, +lay: Cb.Lay, +ak: String, +ax: List<&2, H.H>, +ms: E.EmSt, acc: List<&2, ArmD>) -> ArmsM:
  match as:
    case Nil{}:
      ArmsM{List.reverse(&2, ArmD, acc), ms}
    case Con{Ca.Ma{+k, +h}, r}:
      +p = ctr.armd(k, h, sw, lay, ak, ax, ms)
      ctrs.armd(r, sw, lay, ak, ax, armd.snd(p), armd.fst(p) <> acc)

def arms.of(rows: Maybe<&2, List<&2, Ca.Row>>, +x: H.H, +sw: String, +lay: Cb.Lay, +adt: H.H, +ms: E.EmSt) -> ArmsM:
  match rows:
    case Some{rs}:
      ArmsM{rows.armd(rs, sw), ms}
    case None{}:
      +ak = adt.k(adt)
      ctrs.armd(Ca.mat.ctrs(bk.of(ms), x, ak), sw, lay, ak, Cb.adt.xs(adt), ms, Nil{})

def mat.tab(t: Maybe<&2, String>, +x: H.H, +ret: H.H, +rows: Maybe<&2, List<&2, Ca.Row>>, +cx: MatC, +adt: H.H, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match t:
    case Some{s}:
      +lr = lay.of(ms, Some{ret})
      +r = F.emit.put(sc, E.laym.ms(lr), cx.dst(cx), E.val.new([s], E.laym.l(lr), Nil{}, False{}))
      M{js, vs, E.scm.sc(r), E.scm.ms(r)}
    case None{}:
      +am = arms.of(rows, x, cx.sw(cx), cx.lay(cx), adt, ms)
      +as = armsm.as(am)
      +n = List.length(&2, ArmD, as)
      M{ChRun{as, 0n, Nat.sub(n, 1n), Nat.is_eq(n, 1n), lines.n(sc), Nil{}, sc, cx} <> js, vs, sc, armsm.ms(am)}

def mat.bind(rows: Maybe<&2, List<&2, Ca.Row>>, +self: H.H, +u: E.Val, +adt: H.H, +sc: E.Sc, +ms: E.EmSt) -> E.ScM:
  match rows:
    case Some{rs}:
      E.bind.uses(sc, ms, self, u, rows.arms(rs), adt)
    case None{}:
      E.ScM{sc, ms}

def mat.lay(word: Bool, +ak: String, +a0: E.Val, +at: Cb.Lay, +ms: E.EmSt) -> E.LayM:
  match word:
    case True{}:
      +nr = Ca.es.node(E.emst.es(ms), ak)
      E.LayM{Ca.layes.l(nr), E.emst.set.es(ms, Ca.layes.es(nr))}
    case False{}:
      E.LayM{Bool.pick(Cb.Lay, E.lay.lazy(a0, at), Cb.BOX(), at), ms}

def mat.at(r: MatR, +x: H.H, +self: H.H, +args: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc) -> M:
  match r:
    case MatR{+adt, +ret, +rows, cells, +ms}:
      +ak = adt.k(adt)
      +word = is.w32(Cb.word.lay(ak))
      +a0 = Maybe.default(&2, E.Val, List.head(&2, E.Val, args), E.val.new(Nil{}, Cb.BOX(), Nil{}, False{}))
      +ar = E.lay.at(ms, Some{adt}, a0)
      +lr = mat.lay(word, ak, a0, E.laym.l(ar), E.laym.ms(ar))
      +lay = E.laym.l(lr)
      +vt = E.val.to(sc, E.laym.ms(lr), a0, Bool.pick(Cb.Lay, word, Cb.W32(), lay))
      +vh = E.val.hold(E.vsc.sc(vt), E.vsc.ms(vt), E.vsc.v(vt), "s")
      +u = E.vsc.v(vh)
      +br = mat.bind(rows, self, u, adt, E.vsc.sc(vh), E.vsc.ms(vh))
      +sw = Maybe.default(&2, String, List.head(&2, String, E.val.ws(u)), "")
      +tb = emit.tab(cells, ret, sw, E.scm.ms(br))
      mat.tab(som.s(tb), x, ret, rows, MatC{sw, u, lay, word, ak, List.tail(&2, E.Val, args), dst}, adt, js, vs, E.scm.sc(br), som.ms(tb))

def mat.go(x: H.H, +ty: Maybe<&2, H.H>, +args: List<&2, E.Val>, +dst: Maybe<&2, E.Val>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match x:
    case H.HEfq{s}:
      M{js, vs, E.file.push(E.spare.flush(sc), ["err_post(e.mem, ERR_TAGS);", "return 0;"]), ms}
    case x1:
      # comp.ts opens each arm object once (term_open's memo); an arm
      # binder made without a tag (an instance's, a substitution's) opens
      # fresh each time here, so arm_self would read its fields' uses on
      # other probes than the body's: tag the arms first
      +tr = Ca.es.tag1(E.emst.es(ms), x1)
      +x2 = Ca.hes.h(tr)
      +pr = Ca.es.probe("s", Ca.hes.es(tr))
      +self = Ca.hes.h(pr)
      mat.at(mat.rows(E.emst.set.es(ms, Ca.hes.es(pr)), x2, ty, self), x2, self, args, dst, js, vs, sc)
# emit_fork
# ---------

def fs.ps(+f: Fs) -> List<&2, H.H>:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      ps

def fs.b(+f: Fs) -> H.H:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      b

def fs.n(+f: Fs) -> Nat:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      n

def fs.fork(+f: Fs) -> Bool:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      fork

def fs.name(+f: Fs) -> String:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      name

def fs.hold(+f: Fs) -> List<&2, E.Ub>:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      hold

def fs.sps(+f: Fs) -> List<&2, Cb.Sp>:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      sps

def fs.chains(+f: Fs) -> List<&2, H.H>:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      chains

def fs.pl(+f: Fs) -> List<&2, H.H>:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      pl

def fs.xl(+f: Fs) -> List<&2, H.H>:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      xl

def fs.pos(+f: Fs) -> Map<&2, U32>:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      pos

def fs.depth(+f: Fs) -> U32:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      depth

def fs.i(+f: Fs) -> Nat:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      i

def fs.prev(+f: Fs) -> U32:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      prev

def fs.rest0(+f: Fs) -> List<&2, H.H>:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      rest0

def fs.set.hold(+f: Fs, +h: List<&2, E.Ub>) -> Fs:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      Fs{ps, b, n, fork, name, h, sps, chains, pl, xl, pos, depth, i, prev, rest0}

def fs.set.chains(+f: Fs, +cs: List<&2, H.H>) -> Fs:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      Fs{ps, b, n, fork, name, hold, sps, cs, pl, xl, pos, depth, i, prev, rest0}

# the next call: the calls, chains, binders and values left, the stack
def fs.next(+f: Fs, +sr: List<&2, Cb.Sp>, +cr: List<&2, H.H>, +pos2: Map<&2, U32>, +d2: U32, +pv: U32) -> Fs:
  match f:
    case Fs{ps, b, n, fork, name, hold, sps, chains, pl, xl, pos, depth, i, prev, rest0}:
      Fs{ps, b, n, fork, name, hold, sr, cr, List.tail(&2, H.H, pl), List.tail(&2, H.H, xl), pos2, d2, Nat.add(i, 1n), pv, rest0}

# the let's values
def fork.xv(x: H.H) -> List<&2, H.H>:
  match x:
    case H.HLet{bs, cl, s}:
      Cb.hb.vals(bs)
    case _:
      Nil{}

type SpsEs is Data:
  SpsEs{sps: List<&2, Cb.Sp>, es: Ca.Es}

def spses.sps(+r: SpsEs) -> List<&2, Cb.Sp>:
  match r:
    case SpsEs{sps, es}:
      sps

def spses.es(+r: SpsEs) -> Ca.Es:
  match r:
    case SpsEs{sps, es}:
      es

# x.v.map(term_spine)
def fork.sps(xs: List<&2, H.H>, +e: Ca.Es, acc: List<&2, Cb.Sp>) -> SpsEs:
  match xs:
    case Nil{}:
      SpsEs{List.reverse(&2, Cb.Sp, acc), e}
    case Con{x, r}:
      +sr = Ca.es.spine(e, x)
      fork.sps(r, Ca.spes.es(sr), Ca.spes.sp(sr) <> acc)

type HsEs is Data:
  HsEs{hs: List<&2, H.H>, es: Ca.Es}

def hses.hs(+r: HsEs) -> List<&2, H.H>:
  match r:
    case HsEs{hs, es}:
      hs

def hses.es(+r: HsEs) -> Ca.Es:
  match r:
    case HsEs{hs, es}:
      es

# calls.map((_, i) => let_open(o.ps.slice(i + 1), x.v.slice(i + 1), o.b))
def fork.chains(ps: List<&2, H.H>, +vs: List<&2, H.H>, +b: H.H, +e: Ca.Es, acc: List<&2, H.H>) -> HsEs:
  match ps:
    case Nil{}:
      HsEs{List.reverse(&2, H.H, acc), e}
    case Con{p, +pr}:
      +vr = List.tail(&2, H.H, vs)
      +lr = Ca.es.let.open(e, pr, vr, b, Nil{})
      fork.chains(pr, vr, b, Ca.hes.es(lr), Ca.hes.h(lr) <> acc)

# x.v.filter((_, i) => i !== j)
def drop.at(+xs: List<&2, H.H>, +j: Nat) -> List<&2, H.H>:
  List.append(&2, H.H, List.take(&2, H.H, xs, j), List.drop(&2, H.H, xs, Nat.add(j, 1n)))

# the fork block's emit_args, each on { ...pl, rest: [...x.v without
# its own, o.b] }, then ForkBlk
def fork.blk.js(sps: List<&2, Cb.Sp>, +xv: List<&2, H.H>, +b: H.H, +j: Nat, tl: List<&2, J>) -> List<&2, J>:
  match sps:
    case Nil{}:
      tl
    case Con{c, r}:
      Rest{List.append(&2, H.H, drop.at(xv, j), [b])} <> ArgsGo{c, False{}, True{}} <> fork.blk.js(r, xv, b, Nat.add(j, 1n), tl)

type WsMv is Data:
  WsMv{ws: List<&2, List<&2, String>>, vs: List<&2, Mv>}

def wsmv.ws(+r: WsMv) -> List<&2, List<&2, String>>:
  match r:
    case WsMv{ws, vs}:
      ws

def wsmv.vs(+r: WsMv) -> List<&2, Mv>:
  match r:
    case WsMv{ws, vs}:
      vs

# the k last emit_args's words, first first
def mv.pop.ws(+k: Nat, +vs: List<&2, Mv>, acc: List<&2, List<&2, String>>) -> WsMv:
  match k vs:
    case 1n+k2 Con{MvVs{xs}, r}:
      mv.pop.ws(k2, r, val.ws.all(xs) <> acc)
    case _ _:
      WsMv{acc, vs}

def fork.hold.at(owned: Bool, +b: H.H, +p: H.H, +pid: U32, +bd: E.Bind, +ms: E.EmSt, +acc: List<&2, E.Ub>) -> UbM:
  match owned:
    case True{}:
      UbM{E.Ub{p, pid, bd} <> acc, ms}
    case False{}:
      +ur = Ca.es.uses(E.emst.es(ms), [b], pid)
      UbM{Bool.pick(List<&2, E.Ub>, U32.is_gt(Ca.ues.u(ur), 0), E.Ub{p, pid, bd} <> acc, acc), E.emst.set.es(ms, Ca.ues.es(ur))}

# hold: pl.uses's bindings owning a word, or used in o.b
def fork.hold(us: List<&2, E.Ub>, +b: H.H, +ms: E.EmSt, +acc: List<&2, E.Ub>) -> UbM:
  match us:
    case Nil{}:
      UbM{List.reverse(&2, E.Ub, acc), ms}
    case Con{E.Ub{+p, +pid, +bd}, r}:
      +owned = Bool.not(List.is_empty(&2, String, E.val.owned(E.bind.val(bd))))
      +hr = fork.hold.at(owned, b, p, pid, bd, ms, acc)
      fork.hold(r, b, ubm.ms(hr), ubm.us(hr))

def ubs.ws(us: List<&2, E.Ub>) -> List<&2, String>:
  match us:
    case Nil{}:
      Nil{}
    case Con{E.Ub{p, pid, bd}, r}:
      List.append(&2, String, E.val.ws(E.bind.val(bd)), ubs.ws(r))

# each call's task in the join: e.mem[jn + idx] = term_tsk(fj, ...)
def fork.tasks(sps: List<&2, Cb.Sp>, margs: List<&2, List<&2, String>>, +jn: String, +jt: String, +idx: U32, +sc: E.Sc, +ms: E.EmSt) -> E.ScM:
  match sps margs:
    case Con{c, r} Con{a, ar}:
      +k = Maybe.default(&2, String, Cb.sp.k(c), "")
      +fr = F.ms.fid(ms, k)
      +fj = E.sm.s(fr)
      +t = F.emit.task(sc, E.sm.ms(fr), fj, 0, a, jt, U32.show(idx))
      +sc1 = E.file.push(E.ssc.sc(t), ["e.mem[" ++ jn ++ " + " ++ U32.show(idx) ++ "] = term_tsk(" ++ fj ++ ", " ++ E.ssc.s(t) ++ ");"])
      +fn = Ca.es.fun(E.emst.es(E.ssc.ms(t)), k)
      +nk = U32.from_nat(List.length(&2, Cb.Ki, Cb.lay.ks(Cb.fn.ret(Ca.fnes.f(fn)))))
      fork.tasks(r, ar, jn, jt, (idx + nk : U32), sc1, E.emst.set.es(E.ssc.ms(t), Ca.fnes.es(fn)))
    case _ _:
      E.ScM{sc, ms}

# the fork block's end: its tasks, the join's return; pl's uses dropped
def fork.blk(+f: Fs, +u0: List<&2, E.Ub>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +pw = mv.pop.ws(fs.n(f), vs, Nil{})
  +hr = fork.hold(E.sc.uses(sc), fs.b(f), ms, Nil{})
  +hold = ubm.us(hr)
  +caps = ubs.ws(hold)
  +fr = F.ms.fid(ubm.ms(hr), fs.name(f))
  +fid = E.sm.s(fr)
  +t = F.emit.task(sc, E.sm.ms(fr), fid, U32.from_nat(fs.n(f)), caps, "WL_CONT", "WL_IDX")
  +jn = E.ssc.s(t)
  +jt = "term_tsk(" ++ fid ++ ", " ++ jn ++ ")"
  +tr = fork.tasks(fs.sps(f), wsmv.ws(pw), jn, jt, U32.from_nat(List.length(&2, String, caps)), E.ssc.sc(t), E.ssc.ms(t))
  +sc2 = F.block.close(E.file.push(E.scm.sc(tr), ["return " ++ jt ++ ";"]))
  +sc3 = E.sc.set.rest(E.sc.set.uses(sc2, u0), fs.rest0(f))
  M{ForkSeq{fs.set.hold(f, hold)} <> js, wsmv.vs(pw), sc3, E.scm.ms(tr)}

# the chains, then the calls in turn
def fork.seq(+f: Fs, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +ps = fs.ps(f)
  +cr = fork.chains(ps, fs.xl(f), fs.b(f), E.emst.es(ms), Nil{})
  M{ForkArg{fs.set.chains(f, hses.hs(cr))} <> js, vs, sc, E.emst.set.es(ms, hses.es(cr))}

type PwR is Data:
  PwR{ws: List<&2, String>, pos: Map<&2, U32>, depth: U32}

def pwr.ws(+r: PwR) -> List<&2, String>:
  match r:
    case PwR{ws, pos, depth}:
      ws

def pwr.pos(+r: PwR) -> Map<&2, U32>:
  match r:
    case PwR{ws, pos, depth}:
      pos

def pwr.depth(+r: PwR) -> U32:
  match r:
    case PwR{ws, pos, depth}:
      depth

# [...sc.uses].filter(([p]) => !i || p === o.ps[i - 1]), each one's
# words placed on the stack
def fork.ws(us: List<&2, E.Ub>, +all: Bool, +prev: U32, +pos: Map<&2, U32>, +depth: U32, +acc: List<&2, String>) -> PwR:
  match us:
    case Nil{}:
      PwR{acc, pos, depth}
    case Con{E.Ub{p, +pid, +bd}, r}:
      +ws = E.val.ws(E.bind.val(bd))
      +hit = Bool.or(all, U32.is_eq(pid, prev))
      +p2 = Bool.pick(Map<&2, U32>, hit, Map.set(&2, U32, pos, U32.show(pid), depth), pos)
      +d2 = Bool.pick(U32, hit, (depth + U32.from_nat(List.length(&2, String, ws)) : U32), depth)
      fork.ws(r, all, prev, p2, d2, Bool.pick(List<&2, String>, hit, List.append(&2, String, acc, ws), acc))

def stk.lines(ws: List<&2, String>, +j: U32) -> List<&2, String>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, r}:
      ("STK(" ++ U32.show(j) ++ ") = " ++ w ++ ";") <> stk.lines(r, (j + 1 : U32))

# the frame push: ws, then the continuation
def room.lines(+ws: List<&2, String>, +kf: String) -> List<&2, String>:
  +fr = List.append(&2, String, ws, [kf])
  +n = Nat.show(List.length(&2, String, fr))
  ("WL_ROOM(" ++ n ++ ");") <> List.append(&2, String, stk.lines(fr, 0), ["WL_PUSHN(" ++ n ++ ");"])

# emit_chain over ["seq", frame push] and (not forking) ["", the task
# continuation]; its arms allocate nothing, so nothing is hoisted
def fork.room(fork: Bool, +ws: List<&2, String>, +kf: String, +sc: E.Sc, +ms: E.EmSt) -> E.ScM:
  match fork:
    case True{}:
      E.ScM{E.file.push(E.seg.ref(sc, kf), room.lines(ws, kf)), ms}
    case False{}:
      +sc1 = F.block.open(sc, "if (seq) {")
      +sc2 = E.file.push(E.seg.ref(sc1, kf), room.lines(ws, kf))
      +sc3 = F.block.open(F.sc.tab.add(sc2, False{}), "} else {")
      +t = F.emit.task(sc3, ms, kf, 1, ws, "WL_CONT", "WL_IDX")
      +sc4 = E.file.push(E.ssc.sc(t), ["WL_CONT = term_tsk(" ++ kf ++ ", " ++ E.ssc.s(t) ++ ");", "WL_IDX = " ++ Nat.show(List.length(&2, String, ws)) ++ ";"])
      E.ScM{F.block.close(sc4), E.ssc.ms(t)}

# [...sc.uses].filter(([p]) => pos.has(p))
def fork.held(us: List<&2, E.Ub>, +pos: Map<&2, U32>, +acc: List<&2, E.Ub>) -> List<&2, E.Ub>:
  match us:
    case Nil{}:
      List.reverse(&2, E.Ub, acc)
    case Con{E.Ub{+p, +pid, +bd}, r}:
      +has = Maybe.is_some(&2, U32, C.mp.find(U32, pos, U32.show(pid)))
      fork.held(r, pos, Bool.pick(List<&2, E.Ub>, has, E.Ub{p, pid, bd} <> acc, acc))

def at.ws(ws: List<&2, String>, +base: U32, +j: U32, +top: U32) -> List<&2, U32>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, r}:
      (((base + j : U32) - top : U32)) <> at.ws(r, base, (j + 1 : U32), top)

# held.flatMap(([p, b]) => b.val.ws.map((_, j) => pos.get(p)! + j - top))
def fork.at(held: List<&2, E.Ub>, +pos: Map<&2, U32>, +top: U32) -> List<&2, U32>:
  match held:
    case Nil{}:
      Nil{}
    case Con{E.Ub{p, +pid, bd}, r}:
      List.append(&2, U32, at.ws(E.val.ws(E.bind.val(bd)), C.mp.get(U32, 0, pos, U32.show(pid)), 0, top), fork.at(r, pos, top))

# ret.ks.map(() => name_local(sc, o.ps[i].k))
def fork.names(ks: List<&2, Cb.Ki>, +k: String, +sc: E.Sc, +ms: E.EmSt, acc: List<&2, String>) -> E.LsSc:
  match ks:
    case Nil{}:
      E.LsSc{List.reverse(&2, String, acc), sc, ms}
    case Con{x, r}:
      +nr = E.name.local(sc, ms, k)
      fork.names(r, k, E.ssc.sc(nr), E.ssc.ms(nr), E.ssc.s(nr) <> acc)

# a call's end: its frame pushed, its jump, its continuation's segment
# opened on the held bindings, its result bound
def fork.call(+f: Fs, +c: Cb.Sp, +ch: H.H, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +cargs = val.ws.all(mv.vs(vs))
  +k = Maybe.default(&2, String, Cb.sp.k(c), "")
  +nm = E.emst.seg.name(ms, "k")
  +kn = E.sm.s(nm)
  +sc1 = E.spare.flush(sc.rest.set(sc, fs.rest0(f)))
  +wr = fork.ws(E.sc.uses(sc1), Nat.is_eq(fs.i(f), 0n), fs.prev(f), fs.pos(f), fs.depth(f), Nil{})
  +depth = pwr.depth(wr)
  +pos = pwr.pos(wr)
  +fr = F.ms.fid(E.sm.ms(nm), kn)
  +kf = E.sm.s(fr)
  +rr = fork.room(fs.fork(f), pwr.ws(wr), kf, sc1, E.sm.ms(fr))
  +jr = F.emit.jump(E.scm.sc(rr), E.scm.ms(rr), cargs, k, Bool.and(Bool.not(fs.fork(f)), Cb.sp.b(c)))
  +sc2 = E.scm.sc(jr)
  +top = Bool.pick(U32, Nat.is_lt(Nat.add(fs.i(f), 1n), fs.n(f)), depth, 0)
  +held = fork.held(E.sc.uses(sc2), pos, Nil{})
  +fn = Ca.es.fun(E.emst.es(E.scm.ms(jr)), k)
  +ret = Cb.fn.ret(Ca.fnes.f(fn))
  +rest = List.append(&2, H.H, E.ub.ps(fs.hold(f)), [ch])
  +p = Maybe.default(&2, H.H, List.head(&2, H.H, fs.pl(f)), Cb.DUMMY())
  +x = Maybe.default(&2, H.H, List.head(&2, H.H, fs.xl(f)), Cb.DUMMY())
  +nr = fork.names(Cb.lay.ks(ret), Cb.var.k(p), sc2, E.emst.set.es(E.scm.ms(jr), Ca.fnes.es(fn)), Nil{})
  +rv = E.val.new(E.lssc.ss(nr), ret, Nil{}, False{})
  +sc3 = E.lssc.sc(nr)
  +ms3 = F.sc.park(sc3, E.lssc.ms(nr))
  +frame : E.Frame = E.Frame{(depth - top : U32), fork.at(held, pos, top)}
  +op = E.seg.open(sc3, ms3, kn, E.seg.ret(E.sc.seg(sc3)), Some{frame}, held, rv, rest)
  +sc4 = sc.rest.set(E.scm.sc(op), fs.rest0(f))
  +bu = E.bind.uses(sc4, E.scm.ms(op), p, rv, rest, Cb.ty.or(Cb.ty.ann(x)))
  +f2 = fs.next(f, List.tail(&2, Cb.Sp, fs.sps(f)), List.tail(&2, H.H, fs.chains(f)), pos, depth, Cb.var.i(p))
  M{ForkArg{f2} <> js, mv.tail(vs), E.scm.sc(bu), E.scm.ms(bu)}

def bind.or(m: Maybe<&2, E.Bind>, +d: Maybe<&2, E.Bind>) -> E.Bind:
  match m:
    case Some{b}:
      b
    case None{}:
      Maybe.default(&2, E.Bind, d, E.Bind{E.val.new(Nil{}, Cb.BOX(), Nil{}, False{}), 0, Cb.DUMMY()})

# [...hold.keys(), ...o.ps], each with sc.uses.get(p) ?? hold.get(p)
def fork.live(ps: List<&2, H.H>, +us: List<&2, E.Ub>, +hold: List<&2, E.Ub>) -> List<&2, E.Ub>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, r}:
      +pid = Cb.var.i(p)
      E.Ub{p, pid, bind.or(E.ub.find(us, pid), E.ub.find(hold, pid))} <> fork.live(r, us, hold)

def fork.zeros(ws: List<&2, String>) -> List<&2, String>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, r}:
      "0" <> fork.zeros(r)

# live's words: its own if still in sc.uses, else 0
def fork.lws(live: List<&2, E.Ub>, +us: List<&2, E.Ub>) -> List<&2, String>:
  match live:
    case Nil{}:
      Nil{}
    case Con{E.Ub{p, +pid, bd}, r}:
      +ws = E.val.ws(E.bind.val(bd))
      List.append(&2, String, Bool.pick(List<&2, String>, E.ub.has(us, pid), ws, fork.zeros(ws)), fork.lws(r, us))

# after the calls: (forking) the jump to the join and its segment; then
# the let's body
def fork.end(fork: Bool, +f: Fs, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match fork:
    case False{}:
      M{BGo{fs.b(f), None{}, Nil{}, None{}} <> js, vs, sc, ms}
    case True{}:
      +hold = fs.hold(f)
      +us = E.sc.uses(sc)
      +live = fork.live(List.append(&2, H.H, E.ub.ps(hold), fs.ps(f)), us, hold)
      +jr = F.emit.jump(sc, ms, fork.lws(live, us), fs.name(f), False{})
      +sc1 = E.scm.sc(jr)
      +ms1 = F.sc.park(sc1, E.scm.ms(jr))
      +op = E.seg.open(sc1, ms1, fs.name(f), E.seg.ret(E.sc.seg(sc1)), None{}, live, E.val.new(Nil{}, Cb.lay.pack(Nil{}), Nil{}, False{}), [fs.b(f)])
      M{BGo{fs.b(f), None{}, Nil{}, None{}} <> js, vs, sc.rest.set(E.scm.sc(op), fs.rest0(f)), E.scm.ms(op)}

# the next call's emit_args on { ...sc, rest: [chain[i]] }, or the end
def fork.arg.at(sps: List<&2, Cb.Sp>, chs: List<&2, H.H>, +f: Fs, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match sps chs:
    case Con{+c, r} Con{+ch, cr}:
      M{ArgsGo{c, False{}, False{}} <> ForkCall{f, c, ch} <> js, vs, sc.rest.set(sc, [ch]), ms}
    case _ _:
      fork.end(fs.fork(f), f, js, vs, sc, ms)

def fork.arg(+f: Fs, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  fork.arg.at(fs.sps(f), fs.chains(f), f, js, vs, sc, ms)

# emit_fork's start: (forking) the block's spares flushed, the segment
# marked, "if (!seq) {", each call's arguments
def fork.open(fork: Bool, +f: Fs, +xv: List<&2, H.H>, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match fork:
    case False{}:
      M{ForkSeq{f} <> js, vs, sc, ms}
    case True{}:
      +sc1 = E.spare.flush(sc)
      +sc2 = E.sc.set.seg(sc1, E.seg.or.fork(E.sc.seg(sc1), True{}))
      +u0 = E.sc.uses(sc2)
      +sc3 = F.block.open(sc2, "if (!seq) {")
      M{fork.blk.js(fs.sps(f), xv, fs.b(f), 0n, ForkBlk{f, u0} <> js), vs, sc3, ms}

def fork.go(+x: H.H, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  +or = Ca.es.open(E.emst.es(ms), x)
  +o = Ca.opes.op(or)
  +ps = Cb.op.ps(o)
  +xv = fork.xv(x)
  +sr = fork.sps(xv, Ca.opes.es(or), Nil{})
  +sps = spses.sps(sr)
  +n = List.length(&2, Cb.Sp, sps)
  +fork = Nat.is_ge(n, 2n)
  +nm = E.emst.seg.name(E.emst.set.es(ms, spses.es(sr)), "j")
  +f : Fs = Fs{ps, Cb.op.b(o), n, fork, E.sm.s(nm), Nil{}, sps, Nil{}, ps, xv, Map.new(&2, U32), 0, 0n, 0, E.sc.rest(sc)}
  fork.open(fork, f, xv, js, vs, sc, E.sm.ms(nm))

# The machine
# -----------

def em.step(j: J, js: List<&2, J>, +vs: List<&2, Mv>, +sc: E.Sc, +ms: E.EmSt) -> M:
  match j:
    case XGo{tm, ty, at}:
      x.peeled(Cb.ty.peel(tm, ty), at, js, vs, sc, ms)
    case BGo{tm, ty, args, dst}:
      b.peeled(Cb.ty.peel(tm, ty), args, dst, js, vs, sc, ms)
    case Rest{rest}:
      M{js, vs, sc.rest.set(sc, rest), ms}
    case PutV{dst}:
      put.v(dst, js, vs, sc, ms)
    case Each{xs, ats, tys, rest, acc}:
      each.at(xs, ats, tys, rest, acc, js, vs, sc, ms)
    case EachPop{xs, ats, tys, rest, acc}:
      M{Each{xs, ats, tys, rest, mv.v(vs) <> acc} <> js, mv.tail(vs), sc, ms}
    case CloGo{x, ty}:
      clo.go(x, ty, js, vs, sc, ms)
    case ArgsGo{ck, jump, fork}:
      args.go(ck, jump, fork, js, vs, sc, ms)
    case Args{ck, jump, fork, lays, bw, Con{a, xr}, Con{+s, sr}, vr, ls, acc, rest}:
      args.at(F.is.var(s), a, ck, jump, fork, lays, bw, xr, sr, vr, ls, acc, rest, js, vs, sc, ms)
    case Args{ck, jump, fork, lays, bw, xs, ss, vr, ls, acc, rest}:
      args.fin(ck, jump, fork, lays, bw, acc, rest, js, vs, sc, ms)
    case ArgsPop{ck, jump, fork, lays, bw, xs, ss, vr, ls, acc, rest}:
      M{Args{ck, jump, fork, lays, bw, xs, ss, vr, ls, Some{mv.v(vs)} <> acc, rest} <> js, mv.tail(vs), sc, ms}
    case SpinFin{ck}:
      spin.fin(ck, js, vs, sc, ms)
    case IntrFin{k, ck, ty}:
      intr.fin(k, ck, ty, js, vs, sc, ms)
    case FfiClo{fid}:
      ffi.clo(fid, js, vs, sc, ms)
    case LetBind{k, p, b, A}:
      let.bind(k, p, b, A, js, vs, sc, ms)
    case Dead{rest}:
      +r = E.bind.dead(sc, ms, rest)
      M{js, vs, E.scm.sc(r), E.scm.ms(r)}
    case Inline{k, h, T, dst}:
      M{BGo{h, Some{T}, mv.vs(vs), dst} <> js, mv.tail(vs), E.sc.set.def(sc, k), ms}
    case JumpTo{k, bang}:
      jump.to(k, bang, js, vs, sc, ms)
    case CtrNat{n, word}:
      ctr.nat(n, word, js, vs, sc, ms)
    case CtrWord{k, ak, el, word}:
      ctr.word(k, ak, el, word, js, vs, sc, ms)
    case CtrNode{k, lay, pos, key}:
      ctr.node(k, lay, pos, key, js, vs, sc, ms)
    case MatGo{x, ty, args, dst}:
      mat.go(x, ty, args, dst, js, vs, sc, ms)
    case ChRun{Con{a, r}, i, last, one, at, al, outer, cx}:
      ch.run(a, r, i, last, one, at, al, outer, cx, js, vs, sc, ms)
    case ChRun{Nil{}, i, last, one, at, al, outer, cx}:
      M{ChFin{one, at, al} <> js, vs, sc, ms}
    case ArmEnd{arms, i, last, one, at, n, al, outer, cx}:
      arm.end(arms, i, last, one, at, n, al, outer, cx, js, vs, sc, ms)
    case ChFin{one, at, al}:
      ch.fin(one, at, al, js, vs, sc, ms)
    case ForkGo{x}:
      fork.go(x, js, vs, sc, ms)
    case ForkBlk{f, u0}:
      fork.blk(f, u0, js, vs, sc, ms)
    case ForkSeq{f}:
      fork.seq(f, js, vs, sc, ms)
    case ForkArg{f}:
      fork.arg(f, js, vs, sc, ms)
    case ForkCall{f, c, ch}:
      fork.call(f, c, ch, js, vs, sc, ms)
    case SetSc{sc2}:
      M{js, vs, sc2, ms}
    case Park{}:
      M{js, vs, sc, F.sc.park(sc, ms)}
    case Push{v}:
      M{js, MvV{v} <> vs, sc, ms}
    case Die{m}:
      die(m, sc, ms, vs)

def em.go(fuel: Nat, m: M) -> M:
  match fuel m:
    case 0n M{js, vs, sc, ms}:
      die("bendbis: the C emitter ran out of fuel", sc, ms, vs)
    case _ M{Nil{}, vs, sc, ms}:
      M{Nil{}, vs, sc, ms}
    case 1n+f M{Con{j, js}, vs, sc, ms}:
      em.go(f, em.step(j, js, vs, sc, ms))


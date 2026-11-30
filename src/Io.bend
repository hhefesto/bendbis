import Base
import ./Core.bend as C
import ./High.bend as H
import ./Show.bend as S
import ./Wnf.bend as W

# Io: `bendbis FILE` on an IO main (main.ts's book_run, comp.ts's io_run)
# =======================================================================
#
# The meaning of a program
# ------------------------
#
# base.bend's IO(A) is `@-R: Type -> @k: (A -> IO.OP<R>) -> IO.OP<R>`: a
# program is its own fold. Applied to a rigid continuation K (a variable no
# term binds), a program's weak head normal form is one of five things, and
# that is all bendbis needs to know about it:
#
#   op(p) = Done{x}           when p(R, K) is K(x): p returned x
#           Halt{code, msg}   IO.die
#           Exit{code}        IO.exit
#           Eff{e, xs, k}     a call of the foreign def e, with its args xs,
#                             waiting on the continuation k
#           Stuck{t}          anything else (a hole, an error), no program
#
# The laws that make op a monad morphism into the free monad on the effects
# follow from base.bend's definitions by beta alone:
#
#   op(IO.pure(x))            = Done{x}
#   op(IO.bind(m, f))         = op(f(x))                  if op(m) = Done{x}
#                             = Eff{e, xs, x => bind(k(x), f)}
#                                                         if op(m) = Eff{e, xs, k}
#                             = op(m)                     if Halt, Exit
#
# so running is the one fold over that tree that answers each Eff as
# comp.ts's runtime does (effs/*.js), in comp.ts's order: a queue of
# computations, each run for at most 64 effects before the next one's turn.
type Op is Data:
  OpDone{x: H.H}
  OpHalt{code: H.H, msg: H.H}
  OpExit{code: H.H}
  OpEff{k: String, xs: List<&2, H.H>, kont: H.H}
  OpStuck{t: H.H}

# K's index: no binder reaches it
def KI() -> U32:
  4294967295

def K() -> H.H:
  H.HVar{"bendbis.k", KI(), C.NoSp{}}

# R: erased (IO's R is -R), so any term will do
def R() -> H.H:
  H.HQnt{C.NoSp{}}

def UNIT() -> H.H:
  H.HCtr{"Unit", Nil{}, C.NoSp{}}

# a program applied to R and K
def start(p: H.H) -> H.H:
  W.ap(W.ap(p, R(), C.NoSp{}), K(), C.NoSp{})

# t's head and its args, the last one first
def spine(t: H.H, acc: List<&2, H.H>) -> H.H & List<&2, H.H>:
  match t:
    case H.HApp{f, x, s}:
      spine(f, x <> acc)
    case H.HAnn{x, T, s}:
      spine(x, acc)
    case t:
      (t, List.reverse(&2, H.H, acc))

def op.var(z: Bool, xs: List<&2, H.H>, t: H.H) -> Op:
  match z xs:
    case True{} Con{x, Nil{}}:
      OpDone{x}
    case _ _:
      OpStuck{t}

def op.ctr(+k: String, ys: List<&2, H.H>, t: H.H) -> Op:
  match ys:
    case Con{c, Con{m, Nil{}}}:
      Bool.pick(Op, String.eq(k, "Halt"), OpHalt{c, m}, OpStuck{t})
    case Con{c, Nil{}}:
      Bool.pick(Op, String.eq(k, "Exit"), OpExit{c}, OpStuck{t})
    case _:
      OpStuck{t}

# a foreign def's call: its args, then R, then the continuation
def op.ref(+k: String, xs: List<&2, H.H>, t: H.H) -> Op:
  match xs:
    case Con{kont, Con{r, as}}:
      OpEff{k, as, kont}
    case _:
      OpStuck{t}

def op.head(r: H.H & List<&2, H.H>, t: H.H) -> Op:
  (h, xs) = r
  match h:
    case H.HVar{k, +i, s}:
      op.var(U32.is_eq(i, KI()), xs, t)
    case H.HCtr{+k, ys, s}:
      op.ctr(k, ys, t)
    case H.HRef{+k, s, b}:
      op.ref(k, xs, t)
    case _:
      OpStuck{t}

# op(p), p already applied to R and K (or a continuation to its answer)
def op.of(+w: W.W, t: H.H) -> Op:
  +v = W.wnf(w, t)
  op.head(spine(v, Nil{}), v)

# Values
# ------

def nf(+w: W.W, t: H.H) -> C.Tm:
  W.snfl(w, t, 0)

def str.end(t: C.Tm) -> Maybe<&2, List<&2, U32>>:
  match t:
    case C.TStr{v, s}:
      Some{v}
    case C.TCtr{+k, Nil{}, s}:
      Bool.pick(Maybe<&2, List<&2, U32>>, String.eq(k, "SNil"), Some{Nil{}}, None{})
    case _:
      None{}

def str.cat(cs: Maybe<&2, List<&2, U32>>, e: Maybe<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match cs e:
    case Some{cs} Some{e}:
      Some{List.append(&2, U32, cs, e)}
    case _ _:
      None{}

def str.at(r: List<&2, C.Tm> & C.Tm) -> Maybe<&2, List<&2, U32>>:
  (cs, t) = r
  str.cat(S.chrs.of(cs), str.end(t))

# a String's code points
def str.of(+w: W.W, t: H.H) -> Maybe<&2, List<&2, U32>>:
  str.at(S.chain("SCon", 2, nf(w, t), Nil{}))

def u32.of(+w: W.W, t: H.H) -> Maybe<&2, U32>:
  S.u32.of("U32", nf(w, t))

# comp.ts's str_out then UTF-8: a surrogate, or past U+10FFFF, is U+FFFD
def cp.out(+c: U32) -> U32:
  Bool.pick(U32, Bool.or(Bool.and(U32.is_ge(c, 55296), U32.is_le(c, 57343)), U32.is_gt(c, 1114111)), 65533, c)

def cps.str(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{c, t}:
      SCon{Chr{cp.out(c)}, cps.str(t)}

def str.cps(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, t}:
      c <> str.cps(t)

def h.str(s: String) -> H.H:
  H.HStr{str.cps(s), C.NoSp{}}

def h.list(xs: List<String>) -> H.H:
  match xs:
    case Nil{}:
      H.HCtr{"Nil", Nil{}, C.NoSp{}}
    case Con{x, t}:
      H.HCtr{"Con", [h.str(x), h.list(t)], C.NoSp{}}

def h.u32(+n: U32) -> H.H:
  H.HU32{n, C.NoSp{}}

def h.done(x: H.H) -> H.H:
  H.HCtr{"Done", [x], C.NoSp{}}

# Fail{(code, message)}
def h.fail(+code: U32, m: String) -> H.H:
  H.HCtr{"Fail", [H.HCtr{"Tuple", [h.u32(code), h.str(m)], C.NoSp{}}], C.NoSp{}}

def h.res(r: Result<&1, &1, U32 & String, H.H>) -> H.H:
  match r:
    case Done{x}:
      h.done(x)
    case Fail{(c, m)}:
      h.fail(c, m)

def res.str(r: Result<&1, &1, U32 & String, String>) -> Result<&1, &1, U32 & String, H.H>:
  match r:
    case Done{s}:
      Done{h.str(s)}
    case Fail{e}:
      Fail{e}

def res.u32(r: Result<&1, &1, U32 & String, U32>) -> Result<&1, &1, U32 & String, H.H>:
  match r:
    case Done{n}:
      Done{h.u32(n)}
    case Fail{e}:
      Fail{e}

def h.ctr0(+k: String) -> H.H:
  H.HCtr{k, Nil{}, C.NoSp{}}

def h.ctr1(+k: String, x: H.H) -> H.H:
  H.HCtr{k, [x], C.NoSp{}}

# The run's state
# ---------------

# A channel (effs/chan.js): its id, its room, the values sent and not yet
# taken, the computations parked on it (oldest first), whether it is shut.
# A parked computation waits to receive (IRecv) or to send v (ISend); a
# try_ one (late) has a timer racing its wake.
type It is Data:
  IRecv{}
  ISend{v: H.H}

type Wr is Data:
  Wr{id: U32, k: H.H, it: It, late: Bool}

type Row is Data:
  Row{id: U32, room: U32, ring: List<&2, H.H>, wait: List<&2, Wr>, shut: Bool}

# A timer (io_park_on): due at ms at, it resumes k with IO.sleep's Unit, or
# with a try_'s Wait{rest} (its waiter wr leaves row unwoken)
type Mo is Data:
  MoUnit{}
  MoLate{row: U32, wr: U32, rest: H.H}

type Wt is Data:
  Wt{at: Nat, k: H.H, mo: Mo}

# io_run's io: the computations waiting their turn, how many have not
# returned, the timers (by at; at a tie, oldest first), the channels, the
# loop's count n, when it next polls the timers, the next fresh id
type St is Data:
  St{runs: List<&2, H.H>, live: U32, waits: List<&2, Wt>, rows: List<&2, Row>, n: U32, look: Nat, ids: U32}

def st.new(t: H.H) -> St:
  St{[t], 1, Nil{}, Nil{}, 0, 0n, 0}

# io_push: t at the back, a fresh computation (fresh 1) or a resumed one
def st.push(st: St, t: H.H, +fresh: U32) -> St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids}:
      St{List.append(&2, H.H, rs, [t]), (live + fresh : U32), ws, ows, n, look, ids}

def st.ret(st: St) -> St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids}:
      St{rs, (live - 1 : U32), ws, ows, n, look, ids}

def st.tick(st: St) -> St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids}:
      St{rs, live, ws, ows, (n + 1 : U32), look, ids}

def st.fresh(st: St) -> U32 & St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids}:
      (ids, St{rs, live, ws, ows, n, look, (ids + 1 : U32)})

# timers
def wt.at(t: Wt) -> Nat:
  match t:
    case Wt{+at, k, mo}:
      at

def wt.le(ts: List<&2, Wt>, x: Wt) -> Bool:
  match ts:
    case Con{t, r}:
      Nat.is_le(wt.at(t), wt.at(x))
    case Nil{}:
      False{}

# io_park_on: after the last one due at or before x's at (z: the first is)
def wt.ins(ts: List<&2, Wt>, +x: Wt, z: Bool) -> List<&2, Wt>:
  match ts z:
    case Con{t, +r} True{}:
      t <> wt.ins(r, x, wt.le(r, x))
    case ts _:
      x <> ts
def wt.is.late(+wr: U32, t: Wt) -> Bool:
  match t:
    case Wt{at, k, MoLate{row, +i, rest}}:
      U32.is_eq(i, wr)
    case _:
      False{}

# cuts waiter wr's timer (chan_timer, then splice)
def wt.cut(ts: List<&2, Wt>, +wr: U32) -> List<&2, Wt>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{+t, +r}:
      Bool.pick(List<&2, Wt>, wt.is.late(wr, t), r, t <> wt.cut(r, wr))

def st.timer(st: St, +x: Wt) -> St:
  match st:
    case St{rs, +live, +ws, ows, +n, +look, +ids}:
      St{rs, live, wt.ins(ws, x, wt.le(ws, x)), ows, n, look, ids}

def st.cut(z: Bool, st: St, +wr: U32) -> St:
  match z st:
    case True{} St{rs, +live, ws, ows, +n, +look, +ids}:
      St{rs, live, wt.cut(ws, wr), ows, n, look, ids}
    case False{} st:
      st

# channels
def row.id(r: Row) -> U32:
  match r:
    case Row{+id, room, ring, wait, shut}:
      id

def rows.get(rs: List<&2, Row>, +id: U32) -> Maybe<&2, Row>:
  match rs:
    case Nil{}:
      None{}
    case Con{+r, t}:
      Bool.pick(Maybe<&2, Row>, U32.is_eq(row.id(r), id), Some{r}, rows.get(t, id))

def rows.set(rs: List<&2, Row>, +r: Row) -> List<&2, Row>:
  match rs:
    case Nil{}:
      [r]
    case Con{+o, +t}:
      Bool.pick(List<&2, Row>, U32.is_eq(row.id(o), row.id(r)), r <> t, o <> rows.set(t, r))

def st.row(st: St, +id: U32) -> Maybe<&2, Row>:
  match st:
    case St{rs, live, ws, ows, n, look, ids}:
      rows.get(ows, id)

def st.put(st: St, r: Row) -> St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids}:
      St{rs, live, ws, rows.set(ows, r), n, look, ids}

def h.chan(+id: U32) -> H.H:
  H.HCtr{"bendbis.chan", [h.u32(id)], C.NoSp{}}

# Effects
# -------

# what an effect does: answers x, parks its computation (a wake or a timer
# resumes it), or ends the run with an exit code (its message said)
type Ef is Data:
  EfGo{x: H.H, st: St}
  EfPark{st: St}
  EfEnd{rc: U32}

def go(x: H.H, st: St) -> IO(Ef):
  IO.pure(Ef, EfGo{x, st})

def stuck(+what: String) -> IO(Ef):
  do IO<Ef>:
    IO.print_err("bendbis: " ++ what)
    return EfEnd{1}

# nl: 0 IO.write, 1 IO.print, 2 IO.print_err
def eff.say(+nl: U32, s: String, st: St) -> IO(Ef):
  match nl:
    case 0:
      do IO<Ef>:
        IO.write(s)
        go(UNIT(), st)
    case 1:
      do IO<Ef>:
        IO.write(s ++ "\n")
        go(UNIT(), st)
    case _:
      do IO<Ef>:
        IO.print_err(s)
        go(UNIT(), st)

def eff.text(m: Maybe<&2, List<&2, U32>>, +k: String, +nl: U32, st: St) -> IO(Ef):
  match m:
    case None{}:
      stuck(k ++ " got a text that is not a String in normal form")
    case Some{cs}:
      eff.say(nl, cps.str(cs), st)

# the i-th of an effect's args, the last one 0
def arg(i: Nat, xs: List<&2, H.H>) -> H.H:
  match i xs:
    case 0n Con{x, t}:
      x
    case 1n+j Con{x, t}:
      arg(j, t)
    case _ _:
      H.HHol{"bendbis: an effect with too few arguments", C.NoSp{}}

def eff.env(m: Maybe<&2, List<&2, U32>>, st: St) -> IO(Ef):
  match m:
    case None{}:
      stuck("IO.get_env got a name that is not a String in normal form")
    case Some{cs}:
      do IO<Ef>:
        r : Result<&1, &1, U32 & String, String> <- IO.get_env(cps.str(cs))
        go(h.res(res.str(r)), st)

# IO.sleep: parks until ms from now
def eff.sleep(m: Maybe<&2, U32>, kont: H.H, st: St) -> IO(Ef):
  match m:
    case None{}:
      stuck("IO.sleep got a time that is not a U32 in normal form")
    case Some{+ms}:
      do IO<Ef>:
        t : Nat <- IO.now()
        return EfPark{st.timer(st, Wt{Nat.add(t, U32.to_nat(ms)), kont, MoUnit{}})}

# Channels
# --------

# a channel's handle, read
def chan.id.at(t: H.H) -> Maybe<&2, U32>:
  match t:
    case H.HCtr{+k, Con{H.HU32{+i, u}, Nil{}}, s}:
      Bool.pick(Maybe<&2, U32>, String.eq(k, "bendbis.chan"), Some{i}, None{})
    case _:
      None{}

def chan.id(+w: W.W, t: H.H) -> Maybe<&2, U32>:
  chan.id.at(W.wnf(w, t))

# chan_wake: the first waiter leaves, its computation resumed with x (a
# try_ one with Ready{x}, its timer cut); its item, the row, the state
type Wk is Data:
  Wk{it: It, row: Row, st: St}

def wake.x(late: Bool, x: H.H) -> H.H:
  match late:
    case True{}:
      h.ctr1("Ready", x)
    case False{}:
      x

def wake(r: Row, x: H.H, st: St) -> Wk:
  match r:
    case Row{+id, +room, ring, Con{Wr{+wid, k, it, +late}, ws}, +shut}:
      Wk{it, Row{id, room, ring, ws, shut}, st.push(st.cut(late, st, wid), W.ap(k, wake.x(late, x), C.NoSp{}), 0)}
    case r:
      Wk{IRecv{}, r, st}

# what a put or a get gives: its answer (None: it would wait), the row, the
# state
type Pr is Data:
  Pr{x: Maybe<&2, H.H>, row: Row, st: St}

def DONE() -> H.H:
  h.done(UNIT())

def head.is.recv(ws: List<&2, Wr>) -> Bool:
  match ws:
    case Con{Wr{i, k, IRecv{}, l}, t}:
      True{}
    case _:
      False{}

def head.is.send(ws: List<&2, Wr>) -> Bool:
  match ws:
    case Con{Wr{i, k, ISend{v}, l}, t}:
      True{}
    case _:
      False{}

def list.len(xs: List<&2, H.H>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, t}:
      (1 + list.len(t) : U32)

def put.wk(r: Wk) -> Pr:
  match r:
    case Wk{it, row, st}:
      Pr{Some{DONE()}, row, st}

def put.room(z: Bool, r: Row, v: H.H, st: St) -> Pr:
  match z r:
    case True{} Row{+id, +room, ring, ws, +shut}:
      Pr{Some{DONE()}, Row{id, room, List.append(&2, H.H, ring, [v]), ws, shut}, st}
    case False{} r:
      Pr{None{}, r, st}

def put.open(z: Bool, r: Row, v: H.H, st: St) -> Pr:
  match z r:
    case True{} r:
      put.wk(wake(r, h.ctr1("Some", v), st))
    case False{} Row{+id, +room, +ring, +ws, +shut}:
      put.room(U32.is_lt(list.len(ring), room), Row{id, room, ring, ws, shut}, v, st)

# chan_put: Done{}, Fail{v} if shut, None if it would wait
def put(r: Row, v: H.H, st: St) -> Pr:
  match r:
    case Row{+id, +room, ring, +ws, True{}}:
      Pr{Some{h.ctr1("Fail", v)}, Row{id, room, ring, ws, True{}}, st}
    case Row{+id, +room, ring, +ws, False{}}:
      put.open(head.is.recv(ws), Row{id, room, ring, ws, False{}}, v, st)

def it.v(it: It) -> H.H:
  match it:
    case ISend{v}:
      v
    case IRecv{}:
      UNIT()

# chan_take's refill: the first sender's item joins the ring
def take.wk(v: H.H, r: Wk) -> Pr:
  match r:
    case Wk{it, Row{+id, +room, ring, ws, +shut}, st}:
      Pr{Some{h.ctr1("Some", v)}, Row{id, room, List.append(&2, H.H, ring, [it.v(it)]), ws, shut}, st}

def take.at(z: Bool, v: H.H, r: Row, st: St) -> Pr:
  match z:
    case True{}:
      take.wk(v, wake(r, DONE(), st))
    case False{}:
      Pr{Some{h.ctr1("Some", v)}, r, st}

def get.wk(r: Wk) -> Pr:
  match r:
    case Wk{it, row, st}:
      Pr{Some{h.ctr1("Some", it.v(it))}, row, st}

def get.shut(r: Row, st: St) -> Pr:
  match r:
    case Row{+id, +room, ring, ws, True{}}:
      Pr{Some{h.ctr0("None")}, Row{id, room, ring, ws, True{}}, st}
    case r:
      Pr{None{}, r, st}

def get.empty(z: Bool, r: Row, st: St) -> Pr:
  match z:
    case True{}:
      get.wk(wake(r, DONE(), st))
    case False{}:
      get.shut(r, st)

# chan_get: Some{v}, None{} at the end, None if it would wait
def get(r: Row, st: St) -> Pr:
  match r:
    case Row{+id, +room, Con{v, ring}, +ws, +shut}:
      take.at(head.is.send(ws), v, Row{id, room, ring, ws, shut}, st)
    case Row{+id, +room, Nil{}, +ws, +shut}:
      get.empty(head.is.send(ws), Row{id, room, Nil{}, ws, shut}, st)

def list.wlen(xs: List<&2, Wr>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, t}:
      (1 + list.wlen(t) : U32)

# chan_park: k waits on r holding it (late: a try_ timer races it); its id
def park.in(r: Row, f: U32 & St, k: H.H, it: It, +late: Bool) -> U32 & St:
  match r:
    case Row{+id, +room, ring, ws, +shut}:
      (+i, st) = f
      (i, st.put(st, Row{id, room, ring, List.append(&2, Wr, ws, [Wr{i, k, it, late}]), shut}))

def park(r: Row, k: H.H, it: It, +late: Bool, st: St) -> U32 & St:
  park.in(r, st.fresh(st), k, it, late)

def parked(r: U32 & St) -> IO(Ef):
  (i, st) = r
  IO.pure(Ef, EfPark{st})

# the try_ timer: Wait{rest} at at, unless a wake comes first
def parked.late(r: U32 & St, +rid: U32, +at: Nat, k: H.H, rest: H.H) -> IO(Ef):
  (i, st) = r
  IO.pure(Ef, EfPark{st.timer(st, Wt{at, k, MoLate{rid, i, rest}})})

# chan_shut: every waiter wakes, a receiver with None, a sender with Fail
def shut.x(it: It) -> H.H:
  match it:
    case IRecv{}:
      h.ctr0("None")
    case ISend{v}:
      h.ctr1("Fail", v)

def shut.go(fuel: Nat, k: Wk) -> St:
  match fuel k:
    case 1n+p Wk{it, Row{+id, +room, ring, Con{Wr{+wid, +kk, +wit, +late}, ws}, +sh}, st}:
      shut.go(p, wake(Row{id, room, ring, Wr{wid, kk, wit, late} <> ws, sh}, shut.x(wit), st))
    case _ Wk{it, r, st}:
      st.put(st, r)

def shut(r: Row, st: St) -> St:
  match r:
    case Row{+id, +room, ring, +ws, s}:
      shut.go(U32.to_nat(list.wlen(ws)), Wk{IRecv{}, Row{id, room, ring, ws, True{}}, st})

# an answer, or (None) a park
def pr.go(r: Pr, k: H.H, it: It) -> IO(Ef):
  match r:
    case Pr{Some{x}, row, st}:
      IO.pure(Ef, EfGo{x, st.put(st, row)})
    case Pr{None{}, row, st}:
      parked(park(row, k, it, False{}, st))

# a try_: Ready{x} now; Wait{rest} now when ms is 0; else a park with a timer
def pr.try.at(z: Bool, +r: Row, +k: H.H, it: It, rest: H.H, +ms: U32, st: St) -> IO(Ef):
  match z:
    case True{}:
      IO.pure(Ef, EfGo{h.ctr1("Wait", rest), st.put(st, r)})
    case False{}:
      do IO<Ef>:
        t : Nat <- IO.now()
        +rid : U32 = row.id(r)
        parked.late(park(r, k, it, True{}, st), rid, Nat.add(t, U32.to_nat(ms)), k, rest)

def pr.try(r: Pr, k: H.H, it: It, rest: H.H, +ms: U32) -> IO(Ef):
  match r:
    case Pr{Some{x}, row, st}:
      IO.pure(Ef, EfGo{h.ctr1("Ready", x), st.put(st, row)})
    case Pr{None{}, row, st}:
      pr.try.at(U32.is_eq(ms, 0), row, k, it, rest, ms, st)

def it.of(+n: U32, v: H.H) -> It:
  match n:
    case 0:
      IRecv{}
    case _:
      ISend{v}

# Chan.send (n 1), recv (2), try_send (3), try_recv (4), close (5) on row r
def chan.op(+n: U32, r: Row, +xs: List<&2, H.H>, +w: W.W, kont: H.H, st: St) -> IO(Ef):
  match n:
    case 1:
      +v = arg(0n, xs)
      pr.go(put(r, v, st), kont, ISend{v})
    case 2:
      pr.go(get(r, st), kont, IRecv{})
    case 3:
      +v = arg(1n, xs)
      pr.try(put(r, v, st), kont, ISend{v}, v, Maybe.default(&2, U32, u32.of(w, arg(0n, xs)), 0))
    case 4:
      pr.try(get(r, st), kont, IRecv{}, UNIT(), Maybe.default(&2, U32, u32.of(w, arg(0n, xs)), 0))
    case _:
      IO.pure(Ef, EfGo{UNIT(), shut(r, st)})

def chan.row(m: Maybe<&2, Row>, +n: U32, +xs: List<&2, H.H>, +w: W.W, kont: H.H, st: St) -> IO(Ef):
  match m:
    case None{}:
      stuck("a channel operation got no channel")
    case Some{r}:
      chan.op(n, r, xs, w, kont, st)

def chan.at(m: Maybe<&2, U32>, +n: U32, +xs: List<&2, H.H>, +w: W.W, kont: H.H, +st: St) -> IO(Ef):
  match m:
    case None{}:
      stuck("a channel operation got no channel")
    case Some{+id}:
      chan.row(st.row(st, id), n, xs, w, kont, st)

def chan.new.at(f: U32 & St, +room: U32) -> IO(Ef):
  (+i, st) = f
  IO.pure(Ef, EfGo{h.chan(i), st.put(st, Row{i, room, Nil{}, Nil{}, False{}})})

# Chan.new(room): a fresh channel
def chan.new(m: Maybe<&2, U32>, st: St) -> IO(Ef):
  match m:
    case None{}:
      stuck("Chan.new got a room that is not a U32 in normal form")
    case Some{+room}:
      chan.new.at(st.fresh(st), room)

# the args of Chan.send (A, chan, value), recv (A, chan), try_send (A,
# chan, value, ms), try_recv (A, chan, ms), close (A, chan): the chan's
# place, the last one 0
def chan.pos(+n: U32) -> Nat:
  match n:
    case 1:
      1n
    case 3:
      2n
    case 4:
      1n
    case _:
      0n

# The effects
# -----------

def eff.code(+k: String) -> U32:
  Bool.pick(U32, String.eq(k, "IO.print"), 1, Bool.pick(U32, String.eq(k, "IO.write"), 2, Bool.pick(U32, String.eq(k, "IO.print_err"), 3, Bool.pick(U32, String.eq(k, "IO.args"), 4, Bool.pick(U32, String.eq(k, "IO.get_env"), 5, Bool.pick(U32, String.eq(k, "IO.now"), 6, Bool.pick(U32, String.eq(k, "IO.random_u32"), 7, Bool.pick(U32, String.eq(k, "IO.thread_count"), 8, Bool.pick(U32, String.eq(k, "IO.spawn"), 9, Bool.pick(U32, String.eq(k, "IO.sleep"), 10, Bool.pick(U32, String.eq(k, "Chan.new"), 11, Bool.pick(U32, String.eq(k, "Chan.send"), 21, Bool.pick(U32, String.eq(k, "Chan.recv"), 22, Bool.pick(U32, String.eq(k, "Chan.try_send"), 23, Bool.pick(U32, String.eq(k, "Chan.try_recv"), 24, Bool.pick(U32, String.eq(k, "Chan.close"), 25, 0))))))))))))))))

def eff.at(+n: U32, +k: String, +xs: List<&2, H.H>, kont: H.H, +w: W.W, st: St) -> IO(Ef):
  match n:
    case 1:
      eff.text(str.of(w, arg(0n, xs)), k, 1, st)
    case 2:
      eff.text(str.of(w, arg(0n, xs)), k, 0, st)
    case 3:
      eff.text(str.of(w, arg(0n, xs)), k, 2, st)
    case 4:
      do IO<Ef>:
        a : List<String> <- IO.args()
        go(h.list(List.tail(&1, String, a)), st)
    case 5:
      eff.env(str.of(w, arg(0n, xs)), st)
    case 6:
      do IO<Ef>:
        t : Nat <- IO.now()
        go(H.HNat{U32.from_nat(t), C.NoSp{}}, st)
    case 7:
      do IO<Ef>:
        r : Result<&1, &1, U32 & String, U32> <- IO.random_u32()
        go(h.res(res.u32(r)), st)
    case 8:
      go(h.u32(1), st)
    case 9:
      go(UNIT(), st.push(st, start(arg(0n, xs)), 1))
    case 10:
      eff.sleep(u32.of(w, arg(0n, xs)), kont, st)
    case 11:
      chan.new(u32.of(w, arg(0n, xs)), st)
    case 21:
      chan.at(chan.id(w, arg(chan.pos(1), xs)), 1, xs, w, kont, st)
    case 22:
      chan.at(chan.id(w, arg(chan.pos(2), xs)), 2, xs, w, kont, st)
    case 23:
      chan.at(chan.id(w, arg(chan.pos(3), xs)), 3, xs, w, kont, st)
    case 24:
      chan.at(chan.id(w, arg(chan.pos(4), xs)), 4, xs, w, kont, st)
    case 25:
      chan.at(chan.id(w, arg(chan.pos(5), xs)), 5, xs, w, kont, st)
    case _:
      stuck("no effect registers " ++ k ++ " yet (milestone 4b)")

def eff.run(+k: String, +xs: List<&2, H.H>, kont: H.H, +w: W.W, st: St) -> IO(Ef):
  eff.at(eff.code(k), k, xs, kont, w, st)

# The run
# -------

# where the run is: ended with an exit code, at the loop's top, or in a
# computation's slice with left effects to go before the next one's turn
type Cur is Data:
  CEnd{rc: U32}
  CTop{st: St}
  COp{op: Op, left: U32, st: St}

def end(+rc: U32) -> IO(Cur):
  IO.pure(Cur, CEnd{rc})

def say.end(+m: String, +rc: U32) -> IO(Cur):
  do IO<Cur>:
    IO.print_err(m)
    end(rc)

# an exit code (comp.ts: past 255 is an error of its own)
def code.at(z: Bool, +c: U32) -> IO(Cur):
  match z:
    case True{}:
      say.end("bend: exit code must be in 0..255", 1)
    case False{}:
      end(c)

def code(m: Maybe<&2, U32>) -> IO(Cur):
  match m:
    case None{}:
      say.end("bendbis: an exit code that is not a U32 in normal form", 1)
    case Some{+c}:
      code.at(U32.is_gt(c, 255), c)

# IO.die: io_errs(message), then the code
def halt(m: Maybe<&2, List<&2, U32>>, c: Maybe<&2, U32>) -> IO(Cur):
  match m:
    case None{}:
      say.end("bendbis: IO.die got a message that is not a String in normal form", 1)
    case Some{cs}:
      do IO<Cur>:
        IO.print_err(cps.str(cs))
        code(c)

def wr.not(+wid: U32, x: Wr) -> Bool:
  match x:
    case Wr{+i, k, it, l}:
      Bool.not(U32.is_eq(i, wid))

def wrs.drop(ws: List<&2, Wr>, +wid: U32) -> List<&2, Wr>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      Bool.pick(List<&2, Wr>, wr.not(wid, x), x <> wrs.drop(t, wid), t)

def due.drop(m: Maybe<&2, Row>, +wid: U32, st: St) -> St:
  match m:
    case Some{Row{+id, +room, ring, ws, +shut}}:
      st.put(st, Row{id, room, ring, wrs.drop(ws, wid), shut})
    case None{}:
      st

# a due timer's answer to its computation: IO.sleep's Unit, or a try_'s
# Wait{rest}, its waiter gone from the row
def due.one(t: Wt, +st: St) -> St:
  match t:
    case Wt{at, k, MoUnit{}}:
      st.push(st, W.ap(k, UNIT(), C.NoSp{}), 0)
    case Wt{at, k, MoLate{+rid, +wid, rest}}:
      st.push(due.drop(st.row(st, rid), wid, st), W.ap(k, h.ctr1("Wait", rest), C.NoSp{}), 0)

def due.le(ts: List<&2, Wt>, +now: Nat) -> Bool:
  match ts:
    case Con{t, r}:
      Nat.is_le(wt.at(t), now)
    case Nil{}:
      False{}

# io_wait's end: the timers due by now leave, in order, each answering (z:
# the first is due)
def due.go(ts: List<&2, Wt>, +now: Nat, st: St, z: Bool) -> St:
  match ts z:
    case Con{t, +r} True{}:
      due.go(r, now, due.one(t, st), due.le(r, now))
    case _ _:
      st
def st.waits(st: St) -> List<&2, Wt>:
  match st:
    case St{rs, live, ws, ows, n, look, ids}:
      ws

# the timers past now stay
def wt.keep(ts: List<&2, Wt>, +now: Nat) -> List<&2, Wt>:
  match ts:
    case Con{+t, +r}:
      Bool.pick(List<&2, Wt>, Nat.is_le(wt.at(t), now), wt.keep(r, now), t <> r)
    case Nil{}:
      Nil{}

def due(st: St, +now: Nat) -> St:
  match st:
    case St{rs, +live, +ws, ows, +n, +look, +ids}:
      due.go(ws, now, St{rs, live, wt.keep(ws, now), ows, n, look, ids}, due.le(ws, now))

# nothing to run: done, every computation waits on a channel, or the first
# timer is slept for (io_wait blocking)
def idle.wait(ts: List<&2, Wt>, st: St) -> IO(Cur):
  match ts:
    case Nil{}:
      say.end("bend: deadlock: every computation waits on a channel", 1)
    case Con{+t, r}:
      do IO<Cur>:
        t0 : Nat <- IO.now()
        IO.sleep(U32.from_nat(Nat.sub(wt.at(t), t0)))
        +t1 : Nat <- IO.now()
        return CTop{st.tick(due(st, t1))}

def idle(z: Bool, +st: St) -> IO(Cur):
  match z:
    case True{}:
      end(0)
    case False{}:
      idle.wait(st.waits(st), st)

# every 64th turn of the loop, the timers due by now answer (io_wait, not
# blocking), at most every 10 ms unless the first is due
def poll.at(z: Bool, +now: Nat, st: St) -> St:
  match z st:
    case True{} St{rs, +live, ws, ows, +n, +look, +ids}:
      due(St{rs, live, ws, ows, n, Nat.add(now, 10n), ids}, now)
    case False{} st:
      st

def poll.due(ts: List<&2, Wt>, +now: Nat) -> Bool:
  match ts:
    case Con{t, r}:
      Nat.is_le(wt.at(t), now)
    case Nil{}:
      False{}

def poll.now(st: St, +now: Nat) -> St:
  match st:
    case St{rs, +live, +ws, ows, +n, +look, +ids}:
      poll.at(Bool.or(Nat.is_le(look, now), poll.due(ws, now)), now, St{rs, live, ws, ows, n, look, ids})

def poll(z: Bool, st: St) -> IO(St):
  match z:
    case True{}:
      do IO<St>:
        +now : Nat <- IO.now()
        return poll.now(st, now)
    case False{}:
      IO.pure(St, st)

def has(ts: List<&2, Wt>) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, r}:
      True{}

# a computation's turn: its next op, 64 effects to go
def turn.of(st: St, +w: W.W) -> Cur:
  match st:
    case St{Con{t, rs}, +live, ws, ows, +n, +look, +ids}:
      COp{op.of(w, t), 64, St{rs, live, ws, ows, n, look, ids}}
    case st:
      CTop{st}

def top.run(st: St, +w: W.W) -> IO(Cur):
  match st:
    case St{rs, +live, +ws, ows, +n, +look, +ids}:
      do IO<Cur>:
        st2 : St <- poll(Bool.and(U32.is_eq(U32.and(n, 63), 0), has(ws)), St{rs, live, ws, ows, n, look, ids})
        return turn.of(st2, w)

def top(st: St, +w: W.W) -> IO(Cur):
  match st:
    case St{Nil{}, +live, ws, ows, +n, +look, +ids}:
      idle(U32.is_eq(live, 0), St{Nil{}, live, ws, ows, n, look, ids})
    case st:
      top.run(st, w)

# after an effect: the computation parks (its turn ends), or its answer goes
# on in this turn or, the turn's 64 effects spent, at the back of the queue
def next.go(z: Bool, +w: W.W, t: H.H, +left: U32, st: St) -> Cur:
  match z:
    case True{}:
      CTop{st.tick(st.push(st, t, 0))}
    case False{}:
      COp{op.of(w, t), (left - 1 : U32), st}

def next(e: Ef, +w: W.W, kont: H.H, +left: U32) -> Cur:
  match e:
    case EfEnd{+rc}:
      CEnd{rc}
    case EfPark{st}:
      CTop{st.tick(st)}
    case EfGo{x, st}:
      next.go(U32.is_eq(left, 1), w, W.ap(kont, x, C.NoSp{}), left, st)

def step.op(op: Op, +left: U32, st: St, +w: W.W) -> IO(Cur):
  match op:
    case OpDone{x}:
      IO.pure(Cur, CTop{st.tick(st.ret(st))})
    case OpHalt{c, m}:
      halt(str.of(w, m), u32.of(w, c))
    case OpExit{c}:
      code(u32.of(w, c))
    case OpEff{+k, xs, +kont}:
      do IO<Cur>:
        e : Ef <- eff.run(k, xs, kont, w, st)
        return next(e, w, kont, left)
    case OpStuck{t}:
      say.end("bendbis: main's IO program is stuck at " ++ S.term.show(S.NoFl{}, nf(w, t), 0, Nil{}), 1)

# one step: the loop's top, or one op of a turn
def step(c: Cur, +w: W.W) -> IO(Cur):
  match c:
    case CEnd{+rc}:
      end(rc)
    case CTop{st}:
      top(st, w)
    case COp{op, +left, st}:
      step.op(op, left, st, w)

# the run, a step a unit of fuel (a run is bounded, as Bend's loops are)
def loop(fuel: Nat, c: Cur, +w: W.W) -> IO(U32):
  match fuel c:
    case _ CEnd{+rc}:
      IO.pure(U32, rc)
    case 0n _:
      do IO<U32>:
        IO.print_err("bendbis: the run took more than 2^32 - 1 steps")
        return 1
    case 1n+p c:
      do IO<U32>:
        c2 : Cur <- step(c, w)
        loop(p, c2, w)

# runs the program p (main's value) in the book w; its exit code
def run(+w: W.W, p: H.H) -> IO(U32):
  loop(4294967295n, CTop{st.new(start(p))}, w)

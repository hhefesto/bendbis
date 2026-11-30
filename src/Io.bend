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

# A runtime fail-stop (comp.ts throws "bend: ...": a Nat past 2^48 - 1)
# is a hole the run natives leave, named by its message: the first such
# hole in a normal form, if any (fuel bounds the walk)
def is.fail(k: String) -> Bool:
  match k:
    case SCon{Chr{98}, SCon{Chr{101}, SCon{Chr{110}, SCon{Chr{100}, SCon{Chr{58}, SCon{Chr{32}, r}}}}}}:
      True{}
    case _:
      False{}

def fail.go(fuel: Nat, ts: List<&2, C.Tm>) -> Maybe<&2, String>:
  match fuel ts:
    case 1n+p Con{C.THol{+k, s}, r}:
      Bool.pick(Maybe<&2, String>, is.fail(k), Some{k}, fail.go(p, r))
    case 1n+p Con{C.TApp{f, x, s}, r}:
      fail.go(p, f <> x <> r)
    case 1n+p Con{C.TCtr{k, xs, s}, r}:
      fail.go(p, List.append(&2, C.Tm, xs, r))
    case 1n+p Con{C.TAnn{x, T, s}, r}:
      fail.go(p, x <> r)
    case 1n+p Con{C.TLam{k, i, f, s, q}, r}:
      fail.go(p, f <> r)
    case 1n+p Con{C.TMat{k, h, m, s}, r}:
      fail.go(p, h <> m <> r)
    case 1n+p Con{C.TLet{bs, f, s}, r}:
      fail.go(p, f <> r)
    case 1n+p Con{t, r}:
      fail.go(p, r)
    case _ _:
      None{}

def fail.of(t: C.Tm) -> Maybe<&2, String>:
  fail.go(1000000n, [t])

# a String read: its code points, the run's fail-stop, or neither (not a
# String in normal form)
type Sv is Data:
  SvOk{cs: List<&2, U32>}
  SvFail{m: String}
  SvNo{}

def sv.no(m: Maybe<&2, String>) -> Sv:
  match m:
    case Some{k}:
      SvFail{k}
    case None{}:
      SvNo{}

def sv.of(m: Maybe<&2, List<&2, U32>>, +t: C.Tm) -> Sv:
  match m:
    case Some{cs}:
      SvOk{cs}
    case None{}:
      sv.no(fail.of(t))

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

# a text to say: a String, the fail-stop it holds, or neither
def txt.of(+w: W.W, t: H.H) -> Sv:
  +tm = nf(w, t)
  sv.of(str.at(S.chain("SCon", 2, tm, Nil{})), tm)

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

# An operation on a socket (or a listener) in slot slot, parked on it
# (effs/tcp_*.js, udp_*.js): accept, recv (max, bytes), send (the bytes
# left), recv_from (max, bytes), send_to (to host:port the bytes bs, data
# as the program gave it)
type No is Data:
  NAccept{slot: U32}
  NRecv{slot: U32, max: U32, bytes: Bool}
  NSend{slot: U32, rest: List<&2, U32>}
  NRecvFrom{slot: U32, max: U32, bytes: Bool}
  NSendTo{slot: U32, host: String, port: U32, bs: List<&2, U32>, data: H.H}

# A wait (io_park_on): due at ms at, it resumes k with IO.sleep's Unit, or
# with a try_'s Wait{rest} (its waiter wr leaves row unwoken); or a socket
# operation op (a try_ one when tr) on the handle hand, answered once it
# goes through, or at its deadline at (a try_'s) with Wait{rest}; or a
# TCP.connect under way, its answer to come on the host channel ch
type Mo is Data:
  MoUnit{}
  MoLate{row: U32, wr: U32, rest: H.H}
  MoFd{op: No, tr: Bool, hand: H.H}
  MoConn{ch: Chan(Result<&1, &1, U32 & String, Socket>)}

type Wt is Data:
  Wt{at: Nat, k: H.H, mo: Mo}

# io_run's io: the computations waiting their turn, how many have not
# returned, the timers (by at; at a tie, oldest first), the channels, the
# loop's count n, when it next polls the timers, the next fresh id, and
# the host's clock at the run's start (IO.now is performance.now(): the
# milliseconds since the program started)
type St is Data:
  St{runs: List<&2, H.H>, live: U32, waits: List<&2, Wt>, rows: List<&2, Row>, n: U32, look: Nat, ids: U32, t0: Nat}

def st.new(t: H.H, +t0: Nat) -> St:
  St{[t], 1, Nil{}, Nil{}, 0, 0n, 0, t0}

def st.t0(st: St) -> Nat:
  match st:
    case St{rs, live, ws, ows, n, look, ids, t0}:
      t0

# io_push: t at the back, a fresh computation (fresh 1) or a resumed one
def st.push(st: St, t: H.H, +fresh: U32) -> St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids, +t0}:
      St{List.append(&2, H.H, rs, [t]), (live + fresh : U32), ws, ows, n, look, ids, t0}

def st.ret(st: St) -> St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids, +t0}:
      St{rs, (live - 1 : U32), ws, ows, n, look, ids, t0}

def st.tick(st: St) -> St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids, +t0}:
      St{rs, live, ws, ows, (n + 1 : U32), look, ids, t0}

def st.fresh(st: St) -> U32 & St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids, +t0}:
      (ids, St{rs, live, ws, ows, n, look, (ids + 1 : U32), t0})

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
    case St{rs, +live, +ws, ows, +n, +look, +ids, +t0}:
      St{rs, live, wt.ins(ws, x, wt.le(ws, x)), ows, n, look, ids, t0}

def st.cut(z: Bool, st: St, +wr: U32) -> St:
  match z st:
    case True{} St{rs, +live, ws, ows, +n, +look, +ids, +t0}:
      St{rs, live, wt.cut(ws, wr), ows, n, look, ids, t0}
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
    case St{rs, live, ws, ows, n, look, ids, t0}:
      rows.get(ows, id)

def st.put(st: St, r: Row) -> St:
  match st:
    case St{rs, +live, ws, ows, +n, +look, +ids, +t0}:
      St{rs, live, ws, rows.set(ows, r), n, look, ids, t0}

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

def eff.text(m: Sv, +k: String, +nl: U32, st: St) -> IO(Ef):
  match m:
    case SvNo{}:
      stuck(k ++ " got a text that is not a String in normal form")
    case SvFail{e}:
      do IO<Ef>:
        IO.print_err(e)
        return EfEnd{1}
    case SvOk{cs}:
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

# Host resources
# --------------
#
# A File, Socket or Listener the program opens is the host's own (bendbis
# runs on the same runtime, so its answers, errno and messages included,
# are the runtime's), affine as the program's is: the run keeps it in a
# slot of a table, and the program's handle holds the slot's number.

type Hr is Type:
  HrNone{}
  HrFile{f: File}
  HrSock{s: Socket}
  HrLis{l: Listener}
  HrAud{rate: U32, q: Nat, at: Nat}

# the slots, the next one's number
type Rs is Type:
  Rs{n: U32, xs: List<&1, Hr>}

# what an effect does, with the table after it
type Er is Type:
  Er{e: Ef, rs: Rs}

def hr.cons(h: Hr, r: Hr & List<&1, Hr>) -> Hr & List<&1, Hr>:
  (o, xs) = r
  (o, Con{h, xs})

# slot i's resource out, x in its place (a slot past the end: x appended)
def hr.swap(i: Nat, xs: List<&1, Hr>, x: Hr) -> Hr & List<&1, Hr>:
  match i xs:
    case 0n Con{h, t}:
      (h, Con{x, t})
    case 1n+p Con{h, t}:
      hr.cons(h, hr.swap(p, t, x))
    case _ Nil{}:
      (HrNone{}, [x])

def hr.snd(r: Hr & List<&1, Hr>) -> List<&1, Hr>:
  (o, xs) = r
  xs

# a fresh slot holding x: its number and the table
def rs.add(rs: Rs, x: Hr) -> U32 & Rs:
  match rs:
    case Rs{+n, xs}:
      (n, Rs{(n + 1 : U32), hr.snd(hr.swap(U32.to_nat(n), xs, x))})

def rs.put(rs: Rs, +i: U32, x: Hr) -> Rs:
  match rs:
    case Rs{+n, xs}:
      Rs{n, hr.snd(hr.swap(U32.to_nat(i), xs, x))}

# slot i's resource out (an empty slot in its place)
type Tk is Type:
  Tk{h: Hr, rs: Rs}

def tk.of(+n: U32, r: Hr & List<&1, Hr>) -> Tk:
  (h, xs) = r
  Tk{h, Rs{n, xs}}

def rs.take(rs: Rs, +i: U32) -> Tk:
  match rs:
    case Rs{+n, xs}:
      tk.of(n, hr.swap(U32.to_nat(i), xs, HrNone{}))

def h.hand(+k: String, +i: U32) -> H.H:
  H.HCtr{k, [h.u32(i)], C.NoSp{}}

# a handle's slot
def res.id.at(+k: String, t: H.H) -> Maybe<&2, U32>:
  match t:
    case H.HCtr{+k2, Con{H.HU32{+i, u}, Nil{}}, s}:
      Bool.pick(Maybe<&2, U32>, String.eq(k, k2), Some{i}, None{})
    case _:
      None{}

def res.id(+w: W.W, +k: String, t: H.H) -> Maybe<&2, U32>:
  res.id.at(k, W.wnf(w, t))

def er.go(x: H.H, st: St, rs: Rs) -> IO(Er):
  IO.pure(Er, Er{EfGo{x, st}, rs})

def er.stuck(+what: String, rs: Rs) -> IO(Er):
  do IO<Er>:
    IO.print_err("bendbis: " ++ what)
    return Er{EfEnd{1}, rs}

# Values in and out
# -----------------

def tm.str(t: C.Tm) -> Maybe<&2, List<&2, U32>>:
  str.at(S.chain("SCon", 2, t, Nil{}))

def tm.u32s.end(t: C.Tm) -> Bool:
  match t:
    case C.TCtr{+k, Nil{}, s}:
      String.eq(k, "Nil")
    case _:
      False{}

def tm.u32s.go(ts: List<&2, C.Tm>) -> Maybe<&2, List<&2, U32>>:
  match ts:
    case Nil{}:
      Some{Nil{}}
    case Con{t, r}:
      S.chrs.put(S.u32.of("U32", t), tm.u32s.go(r))

def tm.u32s.at(r: List<&2, C.Tm> & C.Tm) -> Maybe<&2, List<&2, U32>>:
  (ts, e) = r
  Bool.pick(Maybe<&2, List<&2, U32>>, tm.u32s.end(e), tm.u32s.go(ts), None{})

# a List<U32>'s values
def u32s.of(+w: W.W, t: H.H) -> Maybe<&2, List<&2, U32>>:
  tm.u32s.at(S.chain("Con", 2, nf(w, t), Nil{}))

def tm.f32s.go(ts: List<&2, C.Tm>) -> Maybe<&2, List<&2, U32>>:
  match ts:
    case Nil{}:
      Some{Nil{}}
    case Con{t, r}:
      S.chrs.put(S.u32.of("F32", t), tm.f32s.go(r))

def tm.f32s.at(r: List<&2, C.Tm> & C.Tm) -> Maybe<&2, List<&2, U32>>:
  (ts, e) = r
  Bool.pick(Maybe<&2, List<&2, U32>>, tm.u32s.end(e), tm.f32s.go(ts), None{})

# a List<F32>'s values, as their bits
def f32s.of(+w: W.W, t: H.H) -> Maybe<&2, List<&2, U32>>:
  tm.f32s.at(S.chain("Con", 2, nf(w, t), Nil{}))

def strs.put(s: Maybe<&2, List<&2, U32>>, r: Maybe<&1, List<String>>) -> Maybe<&1, List<String>>:
  match s r:
    case Some{s} Some{r}:
      Some{cps.str(s) <> r}
    case _ _:
      None{}

def tm.strs.go(ts: List<&2, C.Tm>) -> Maybe<&1, List<String>>:
  match ts:
    case Nil{}:
      Some{Nil{}}
    case Con{t, r}:
      strs.put(tm.str(t), tm.strs.go(r))

def tm.strs.at(r: List<&2, C.Tm> & C.Tm) -> Maybe<&1, List<String>>:
  (ts, e) = r
  Bool.pick(Maybe<&1, List<String>>, tm.u32s.end(e), tm.strs.go(ts), None{})

# a List<String>'s values
def strs.of(+w: W.W, t: H.H) -> Maybe<&1, List<String>>:
  tm.strs.at(S.chain("Con", 2, nf(w, t), Nil{}))

def h.u32s(xs: List<&2, U32>) -> H.H:
  match xs:
    case Nil{}:
      H.HCtr{"Nil", Nil{}, C.NoSp{}}
    case Con{x, t}:
      H.HCtr{"Con", [h.u32(x), h.u32s(t)], C.NoSp{}}

def h.pair(a: H.H, b: H.H) -> H.H:
  H.HCtr{"Tuple", [a, b], C.NoSp{}}

def h.res.map(r: Result<&1, &1, U32 & String, H.H>) -> H.H:
  h.res(r)

def res.unit(r: Result<&1, &1, U32 & String, Unit>) -> Result<&1, &1, U32 & String, H.H>:
  match r:
    case Done{u}:
      Done{UNIT()}
    case Fail{e}:
      Fail{e}

def res.u32s(r: Result<&1, &1, U32 & String, List<&2, U32>>) -> Result<&1, &1, U32 & String, H.H>:
  match r:
    case Done{xs}:
      Done{h.u32s(xs)}
    case Fail{e}:
      Fail{e}

# Files (effs/file_*.js)
# ----------------------

def FILE() -> String:
  "bendbis.file"

def file.slot(r: U32 & Rs, st: St) -> IO(Er):
  (i, rs) = r
  er.go(h.done(h.hand(FILE(), i)), st, rs)

# File.open's and open_bytes' answer: Done{a fresh handle}, or the failure
def file.opened(r: Result<&1, &1, U32 & String, File>, st: St, rs: Rs) -> IO(Er):
  match r:
    case Done{f}:
      file.slot(rs.add(rs, HrFile{f}), st)
    case Fail{(c, m)}:
      er.go(h.fail(c, m), st, rs)

def file.open(p: Maybe<&2, List<&2, U32>>, m: Maybe<&2, List<&2, U32>>, st: St, rs: Rs) -> IO(Er):
  match p m:
    case Some{p} Some{m}:
      do IO<Er>:
        r : Result<&1, &1, U32 & String, File> <- File.open(cps.str(p), cps.str(m))
        file.opened(r, st, rs)
    case _ _:
      er.stuck("File.open got a path or a mode that is not a String in normal form", rs)

def file.open_bytes(p: Maybe<&2, List<&2, U32>>, m: Maybe<&2, List<&2, U32>>, st: St, rs: Rs) -> IO(Er):
  match p m:
    case Some{p} Some{m}:
      do IO<Er>:
        r : Result<&1, &1, U32 & String, File> <- File.open_bytes(p, cps.str(m))
        file.opened(r, st, rs)
    case _ _:
      er.stuck("File.open_bytes got a path or a mode not in normal form", rs)

# an operation on an open file: its handle back beside its answer, the file
# back in its slot
def file.back(+i: U32, r: File & Result<&1, &1, U32 & String, H.H>, st: St, rs: Rs) -> IO(Er):
  (f, x) = r
  er.go(h.pair(h.hand(FILE(), i), h.res(x)), st, rs.put(rs, i, HrFile{f}))

def r.str(r: File & Result<&1, &1, U32 & String, String>) -> File & Result<&1, &1, U32 & String, H.H>:
  (f, x) = r
  (f, res.str(x))

def r.u32s(r: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> File & Result<&1, &1, U32 & String, H.H>:
  (f, x) = r
  (f, res.u32s(x))

def r.u32(r: File & Result<&1, &1, U32 & String, U32>) -> File & Result<&1, &1, U32 & String, H.H>:
  (f, x) = r
  (f, res.u32(x))

def r.unit(r: File & Result<&1, &1, U32 & String, Unit>) -> File & Result<&1, &1, U32 & String, H.H>:
  (f, x) = r
  (f, res.unit(x))

# File.read (op 102), read_line, read_bytes, read_at, size, write,
# write_bytes, write_at (109), on file f in slot i; a, b: its U32 args (max,
# offset), d: its data (code points or bytes)
def file.op(+n: U32, f: File, +i: U32, +a: U32, +b: U32, +d: List<&2, U32>, st: St, rs: Rs) -> IO(Er):
  match n:
    case 102:
      do IO<Er>:
        r : File & Result<&1, &1, U32 & String, String> <- File.read(f, a)
        file.back(i, r.str(r), st, rs)
    case 103:
      do IO<Er>:
        r : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, a)
        file.back(i, r.str(r), st, rs)
    case 104:
      do IO<Er>:
        r : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, a)
        file.back(i, r.u32s(r), st, rs)
    case 105:
      do IO<Er>:
        r : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_at(f, b, a)
        file.back(i, r.u32s(r), st, rs)
    case 106:
      do IO<Er>:
        r : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
        file.back(i, r.u32(r), st, rs)
    case 107:
      do IO<Er>:
        r : File & Result<&1, &1, U32 & String, Unit> <- File.write(f, cps.str(d))
        file.back(i, r.unit(r), st, rs)
    case 108:
      do IO<Er>:
        r : File & Result<&1, &1, U32 & String, Unit> <- File.write_bytes(f, d)
        file.back(i, r.unit(r), st, rs)
    case 109:
      do IO<Er>:
        r : File & Result<&1, &1, U32 & String, Unit> <- File.write_at(f, b, d)
        file.back(i, r.unit(r), st, rs)
    case _:
      do IO<Er>:
        File.close(f)
        er.go(UNIT(), st, rs)

def file.at(+n: U32, t: Tk, +i: U32, +a: U32, +b: U32, +d: List<&2, U32>, st: St) -> IO(Er):
  match t:
    case Tk{HrFile{f}, rs}:
      file.op(n, f, i, a, b, d, st, rs)
    case Tk{h, rs}:
      er.stuck("a file operation got a handle that holds no open file", rs.put(rs, i, h))

def file.go(m: Maybe<&2, U32>, +n: U32, +a: U32, +b: U32, +d: List<&2, U32>, st: St, rs: Rs) -> IO(Er):
  match m:
    case None{}:
      er.stuck("a file operation got no file", rs)
    case Some{+i}:
      file.at(n, rs.take(rs, i), i, a, b, d, st)

def m.u32(m: Maybe<&2, U32>) -> U32:
  Maybe.default(&2, U32, m, 0)

def m.u32s(m: Maybe<&2, List<&2, U32>>) -> List<&2, U32>:
  Maybe.default(&2, List<&2, U32>, m, Nil{})

# the args of File.read, read_line, read_bytes (file, max), read_at (file,
# offset, max), size, close (file), write (file, data), write_bytes (file,
# data), write_at (file, offset, data): the last one 0
def file.eff(+n: U32, +xs: List<&2, H.H>, +w: W.W, st: St, rs: Rs) -> IO(Er):
  match n:
    case 105:
      file.go(res.id(w, FILE(), arg(2n, xs)), n, m.u32(u32.of(w, arg(0n, xs))), m.u32(u32.of(w, arg(1n, xs))), Nil{}, st, rs)
    case 106:
      file.go(res.id(w, FILE(), arg(0n, xs)), n, 0, 0, Nil{}, st, rs)
    case 107:
      file.go(res.id(w, FILE(), arg(1n, xs)), n, 0, 0, m.u32s(str.of(w, arg(0n, xs))), st, rs)
    case 108:
      file.go(res.id(w, FILE(), arg(1n, xs)), n, 0, 0, m.u32s(u32s.of(w, arg(0n, xs))), st, rs)
    case 109:
      file.go(res.id(w, FILE(), arg(2n, xs)), n, 0, m.u32(u32.of(w, arg(1n, xs))), m.u32s(u32s.of(w, arg(0n, xs))), st, rs)
    case 110:
      file.go(res.id(w, FILE(), arg(0n, xs)), n, 0, 0, Nil{}, st, rs)
    case _:
      file.go(res.id(w, FILE(), arg(1n, xs)), n, m.u32(u32.of(w, arg(0n, xs))), 0, Nil{}, st, rs)

# Process.run (effs/process_run.js): the host's own
def proc.done(r: Result<&1, &1, U32 & String, U32 & (String & String)>) -> H.H:
  match r:
    case Done{(c, (o, e))}:
      h.done(h.pair(h.u32(c), h.pair(h.str(o), h.str(e))))
    case Fail{(c, m)}:
      h.fail(c, m)

def proc.run(p: Maybe<&2, List<&2, U32>>, a: Maybe<&1, List<String>>, i: Maybe<&2, List<&2, U32>>, +mx: U32, +ms: U32, st: St, rs: Rs) -> IO(Er):
  match p a i:
    case Some{p} Some{a} Some{i}:
      do IO<Er>:
        r : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run(cps.str(p), a, cps.str(i), mx, ms)
        er.go(proc.done(r), st, rs)
    case _ _ _:
      er.stuck("Process.run got an argument not in normal form", rs)

# Sockets (effs/tcp_*.js, udp_*.js)
# ---------------------------------
#
# The runtime's sockets are non-blocking: an operation that would block
# parks its computation on the socket (io_park_on), and io_wait's select
# answers it once the socket is ready (accept and recv_from park first,
# before any attempt). A run holds the host's own sockets, and where
# io_wait would select it asks each parked operation again (the host's
# try_ form, 0 ms): an operation goes through exactly when its socket is
# ready, so the answers, and their order (the waits' order), are io_wait's.

def SOCK() -> String:
  "bendbis.socket"

def LIS() -> String:
  "bendbis.listener"

# an attempt: the operation's own answer, or (it would block) what is left
# and the operation to ask again
type Ad is Data:
  AdDone{x: H.H}
  AdWait{rest: H.H, op: No}

type At is Type:
  At{a: Ad, rs: Rs}

# never due: a park with no deadline (io_park_on's Infinity)
def INF() -> Nat:
  Nat.add(Nat.mul(16777215n, 16777216n), 16777215n)

# io_bytes: str_out's code points (cp.out) as UTF-8, put in front of acc
# (reversed)
def net.utf8.put(+c: U32, +acc: List<&2, U32>) -> List<&2, U32>:
  Bool.pick(List<&2, U32>, U32.is_lt(c, 128), c <> acc,
    Bool.pick(List<&2, U32>, U32.is_lt(c, 2048), (128 + (c .&. 63 : U32) : U32) <> (192 + (c >> 6n : U32) : U32) <> acc,
      Bool.pick(List<&2, U32>, U32.is_lt(c, 65536), (128 + (c .&. 63 : U32) : U32) <> (128 + ((c >> 6n : U32) .&. 63 : U32) : U32) <> (224 + (c >> 12n : U32) : U32) <> acc,
        (128 + (c .&. 63 : U32) : U32) <> (128 + ((c >> 6n : U32) .&. 63 : U32) : U32) <> (128 + ((c >> 12n : U32) .&. 63 : U32) : U32) <> (240 + (c >> 18n : U32) : U32) <> acc)))

def net.utf8.go(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      List.reverse(&2, U32, acc)
    case Con{+c, t}:
      net.utf8.go(t, net.utf8.put(cp.out(c), acc))

def net.utf8(cs: List<&2, U32>) -> List<&2, U32>:
  net.utf8.go(cs, Nil{})

def h.efail(e: U32 & String) -> H.H:
  (c, m) = e
  h.pair(h.u32(c), h.str(m))

def h.mstr(m: Maybe<&1, String>) -> H.H:
  match m:
    case Some{s}:
      h.ctr1("Some", h.str(s))
    case None{}:
      h.ctr0("None")

def h.mbytes(m: Maybe<&1, List<&2, U32>>) -> H.H:
  match m:
    case Some{bs}:
      h.ctr1("Some", h.u32s(bs))
    case None{}:
      h.ctr0("None")

# a slot that holds no socket of the kind (never: a handle is affine, and
# the slot's kind is the handle's)
def at.bad(+i: U32, t: Tk) -> At:
  match t:
    case Tk{x, rs}:
      At{AdDone{h.fail(9, "Bad file descriptor")}, rs.put(rs, i, x)}

# accept: the new socket in a fresh slot
def at.sock(r: U32 & Rs) -> At:
  (j, rs) = r
  At{AdDone{h.done(h.hand(SOCK(), j))}, rs}

def at.accept.q(p: Poll<&1, &1, Result<&1, &1, U32 & String, Socket>, Unit>, +i: U32, rs: Rs) -> At:
  match p:
    case Ready{Done{s}}:
      at.sock(rs.add(rs, HrSock{s}))
    case Ready{Fail{e}}:
      At{AdDone{h.ctr1("Fail", h.efail(e))}, rs}
    case Wait{u}:
      At{AdWait{UNIT(), NAccept{i}}, rs}

def at.accept.p(+i: U32, r: Listener & Poll<&1, &1, Result<&1, &1, U32 & String, Socket>, Unit>, rs: Rs) -> At:
  (l, p) = r
  at.accept.q(p, i, rs.put(rs, i, HrLis{l}))

def at.accept(+i: U32, t: Tk) -> IO(At):
  match t:
    case Tk{HrLis{l}, rs}:
      do IO<At>:
        r : Listener & Poll<&1, &1, Result<&1, &1, U32 & String, Socket>, Unit> <- TCP.try_accept(l, 0)
        return at.accept.p(i, r, rs)
    case t:
      IO.pure(At, at.bad(i, t))

# recv, recv_bytes
def at.recv.q(p: Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, String>>, Unit>, op: No, rs: Rs) -> At:
  match p:
    case Ready{Done{m}}:
      At{AdDone{h.done(h.mstr(m))}, rs}
    case Ready{Fail{e}}:
      At{AdDone{h.ctr1("Fail", h.efail(e))}, rs}
    case Wait{u}:
      At{AdWait{UNIT(), op}, rs}

def at.recv.p(+i: U32, op: No, r: Socket & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, String>>, Unit>, rs: Rs) -> At:
  (s, p) = r
  at.recv.q(p, op, rs.put(rs, i, HrSock{s}))

def at.recvb.q(p: Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>, Unit>, op: No, rs: Rs) -> At:
  match p:
    case Ready{Done{m}}:
      At{AdDone{h.done(h.mbytes(m))}, rs}
    case Ready{Fail{e}}:
      At{AdDone{h.ctr1("Fail", h.efail(e))}, rs}
    case Wait{u}:
      At{AdWait{UNIT(), op}, rs}

def at.recvb.p(+i: U32, op: No, r: Socket & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>, Unit>, rs: Rs) -> At:
  (s, p) = r
  at.recvb.q(p, op, rs.put(rs, i, HrSock{s}))

def at.recv(+i: U32, +max: U32, bytes: Bool, t: Tk) -> IO(At):
  match bytes t:
    case False{} Tk{HrSock{s}, rs}:
      do IO<At>:
        r : Socket & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, String>>, Unit> <- TCP.try_recv(s, max, 0)
        return at.recv.p(i, NRecv{i, max, False{}}, r, rs)
    case True{} Tk{HrSock{s}, rs}:
      do IO<At>:
        r : Socket & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>, Unit> <- TCP.try_recv_bytes(s, max, 0)
        return at.recvb.p(i, NRecv{i, max, True{}}, r, rs)
    case _ t:
      IO.pure(At, at.bad(i, t))

# send: the bytes left
def at.send.q(p: Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>, +i: U32, rs: Rs) -> At:
  match p:
    case Ready{Done{u}}:
      At{AdDone{h.done(UNIT())}, rs}
    case Ready{Fail{(e, bs)}}:
      At{AdDone{h.ctr1("Fail", h.pair(h.efail(e), h.u32s(bs)))}, rs}
    case Wait{+rest}:
      At{AdWait{h.u32s(rest), NSend{i, rest}}, rs}

def at.send.p(+i: U32, r: Socket & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>, rs: Rs) -> At:
  (s, p) = r
  at.send.q(p, i, rs.put(rs, i, HrSock{s}))

def at.send(+i: U32, bs: List<&2, U32>, t: Tk) -> IO(At):
  match t:
    case Tk{HrSock{s}, rs}:
      do IO<At>:
        r : Socket & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>> <- TCP.try_send_bytes(s, bs, 0)
        return at.send.p(i, r, rs)
    case t:
      IO.pure(At, at.bad(i, t))

# recv_from, recv_bytes_from: (host, port, data)
def at.rf.q(p: Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & String>, Unit>, op: No, rs: Rs) -> At:
  match p:
    case Ready{Done{(a, (n, d))}}:
      At{AdDone{h.done(h.pair(h.str(a), h.pair(h.u32(n), h.str(d))))}, rs}
    case Ready{Fail{e}}:
      At{AdDone{h.ctr1("Fail", h.efail(e))}, rs}
    case Wait{u}:
      At{AdWait{UNIT(), op}, rs}

def at.rf.p(+i: U32, op: No, r: Socket & Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & String>, Unit>, rs: Rs) -> At:
  (s, p) = r
  at.rf.q(p, op, rs.put(rs, i, HrSock{s}))

def at.rfb.q(p: Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & List<&2, U32>>, Unit>, op: No, rs: Rs) -> At:
  match p:
    case Ready{Done{(a, (n, d))}}:
      At{AdDone{h.done(h.pair(h.str(a), h.pair(h.u32(n), h.u32s(d))))}, rs}
    case Ready{Fail{e}}:
      At{AdDone{h.ctr1("Fail", h.efail(e))}, rs}
    case Wait{u}:
      At{AdWait{UNIT(), op}, rs}

def at.rfb.p(+i: U32, op: No, r: Socket & Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & List<&2, U32>>, Unit>, rs: Rs) -> At:
  (s, p) = r
  at.rfb.q(p, op, rs.put(rs, i, HrSock{s}))

def at.rf(+i: U32, +max: U32, bytes: Bool, t: Tk) -> IO(At):
  match bytes t:
    case False{} Tk{HrSock{s}, rs}:
      do IO<At>:
        r : Socket & Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & String>, Unit> <- UDP.try_recv_from(s, max, 0)
        return at.rf.p(i, NRecvFrom{i, max, False{}}, r, rs)
    case True{} Tk{HrSock{s}, rs}:
      do IO<At>:
        r : Socket & Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & List<&2, U32>>, Unit> <- UDP.try_recv_bytes_from(s, max, 0)
        return at.rfb.p(i, NRecvFrom{i, max, True{}}, r, rs)
    case _ t:
      IO.pure(At, at.bad(i, t))

# send_to, send_bytes_to: a datagram goes whole; a failure, or a try_'s
# Wait, carries the data as the program gave it
def at.st.q(p: Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>, op: No, +data: H.H, rs: Rs) -> At:
  match p:
    case Ready{Done{u}}:
      At{AdDone{h.done(UNIT())}, rs}
    case Ready{Fail{(e, bs)}}:
      At{AdDone{h.ctr1("Fail", h.pair(h.efail(e), data))}, rs}
    case Wait{x}:
      At{AdWait{data, op}, rs}

def at.st.p(op: No, +i: U32, +data: H.H, r: Socket & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>, rs: Rs) -> At:
  (s, p) = r
  at.st.q(p, op, data, rs.put(rs, i, HrSock{s}))

def at.st(+i: U32, +host: String, +port: U32, +bs: List<&2, U32>, +data: H.H, t: Tk) -> IO(At):
  match t:
    case Tk{HrSock{s}, rs}:
      do IO<At>:
        r : Socket & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>> <- UDP.try_send_bytes_to(s, host, port, bs, 0)
        return at.st.p(NSendTo{i, host, port, bs, data}, i, data, r, rs)
    case t:
      IO.pure(At, at.bad(i, t))

# an operation asked (once more)
def attempt(op: No, rs: Rs) -> IO(At):
  match op:
    case NAccept{+i}:
      at.accept(i, rs.take(rs, i))
    case NRecv{+i, +max, b}:
      at.recv(i, max, b, rs.take(rs, i))
    case NSend{+i, bs}:
      at.send(i, bs, rs.take(rs, i))
    case NRecvFrom{+i, +max, b}:
      at.rf(i, max, b, rs.take(rs, i))
    case NSendTo{+i, +host, +port, +bs, +data}:
      at.st(i, host, port, bs, data, rs.take(rs, i))

# an answer: beside the handle, as Ready for a try_ (io_ready)
def net.ans(tr: Bool, hand: H.H, x: H.H) -> H.H:
  match tr:
    case True{}:
      h.pair(hand, h.ctr1("Ready", x))
    case False{}:
      h.pair(hand, x)

def net.wait(+late: Bool, +tr: Bool, +at: Nat, op: No, rest: H.H, +hand: H.H, kont: H.H, st: St) -> Ef:
  match late:
    case True{}:
      EfGo{h.pair(hand, h.ctr1("Wait", rest)), st}
    case False{}:
      EfPark{st.timer(st, Wt{at, kont, MoFd{op, tr, hand}})}

# the first attempt's answer: through, too late (a try_ of 0 ms), or parked
def net.first(a: At, +at: Nat, +now: Nat, +tr: Bool, +hand: H.H, kont: H.H, st: St) -> Er:
  match a:
    case At{AdDone{x}, rs}:
      Er{EfGo{net.ans(tr, hand, x), st}, rs}
    case At{AdWait{rest, op}, rs}:
      Er{net.wait(Bool.and(tr, Nat.is_le(at, now)), tr, at, op, rest, hand, kont, st), rs}

def net.go(pf: Bool, op: No, +tr: Bool, +at: Nat, +now: Nat, +hand: H.H, kont: H.H, st: St, rs: Rs) -> IO(Er):
  match pf:
    case True{}:
      IO.pure(Er, Er{EfPark{st.timer(st, Wt{at, kont, MoFd{op, tr, hand}})}, rs})
    case False{}:
      do IO<Er>:
        a : At <- attempt(op, rs)
        return net.first(a, at, now, tr, hand, kont, st)

# an operation started: parked first (pf: accept, recv_from), else tried
# now; a try_ waits ms at most (io_until), the rest for ever
def net.start(+pf: Bool, op: No, +tr: Bool, +ms: U32, +hand: H.H, kont: H.H, st: St, rs: Rs) -> IO(Er):
  do IO<Er>:
    +now : Nat <- IO.now()
    net.go(pf, op, tr, Bool.pick(Nat, tr, Nat.add(now, U32.to_nat(ms)), INF()), now, hand, kont, st, rs)

# the operation, its slot filled in
def no.at(op: No, +i: U32) -> No:
  match op:
    case NAccept{j}:
      NAccept{i}
    case NRecv{j, +max, b}:
      NRecv{i, max, b}
    case NSend{j, bs}:
      NSend{i, bs}
    case NRecvFrom{j, +max, b}:
      NRecvFrom{i, max, b}
    case NSendTo{j, +host, +port, bs, data}:
      NSendTo{i, host, port, bs, data}

def net.slot(m: Maybe<&2, U32>, +pf: Bool, op: No, +tr: Bool, +ms: U32, +hand: H.H, kont: H.H, st: St, rs: Rs) -> IO(Er):
  match m:
    case None{}:
      er.stuck("a socket operation got a handle that holds no socket", rs)
    case Some{+i}:
      net.start(pf, no.at(op, i), tr, ms, hand, kont, st, rs)

# opening: TCP.listen, TCP.connect, UDP.bind (the host's own answer)
def net.slot2(r: U32 & Rs, +k: String, st: St) -> IO(Er):
  (i, rs) = r
  er.go(h.done(h.hand(k, i)), st, rs)

def net.opened(r: Result<&1, &1, U32 & String, Hr>, +k: String, st: St, rs: Rs) -> IO(Er):
  match r:
    case Done{x}:
      net.slot2(rs.add(rs, x), k, st)
    case Fail{(c, m)}:
      er.go(h.fail(c, m), st, rs)

def res.lis(r: Result<&1, &1, U32 & String, Listener>) -> Result<&1, &1, U32 & String, Hr>:
  match r:
    case Done{l}:
      Done{HrLis{l}}
    case Fail{e}:
      Fail{e}

def res.sock(r: Result<&1, &1, U32 & String, Socket>) -> Result<&1, &1, U32 & String, Hr>:
  match r:
    case Done{s}:
      Done{HrSock{s}}
    case Fail{e}:
      Fail{e}

# io_addr: a port at most 65535 and a host that is a canonical decimal
# quad (four parts, each 0 or 1-9 then at most two digits, under 256); the
# parts seen, the digits of this one, its value, whether it began with 0
type Aq is Data:
  Aq{parts: U32, digits: U32, v: U32, zero: Bool}

def aq.dig(+p: U32, +d: U32, +v: U32, +z: Bool, +x: U32) -> Maybe<&2, Aq>:
  Bool.pick(Maybe<&2, Aq>, U32.is_eq(d, 0), Some{Aq{p, 1, x, U32.is_eq(x, 0)}},
    Bool.pick(Maybe<&2, Aq>, Bool.or(z, U32.is_ge(d, 3)), None{}, Some{Aq{p, (d + 1 : U32), ((v * 10 : U32) + x : U32), False{}}}))

def aq.dot(+p: U32, +d: U32, +v: U32) -> Maybe<&2, Aq>:
  Bool.pick(Maybe<&2, Aq>, Bool.or(U32.is_eq(d, 0), U32.is_gt(v, 255)), None{}, Some{Aq{(p + 1 : U32), 0, 0, False{}}})

def aq.step(+c: U32, q: Aq) -> Maybe<&2, Aq>:
  match q:
    case Aq{+p, +d, +v, +z}:
      Bool.pick(Maybe<&2, Aq>, Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57)), aq.dig(p, d, v, z, (c - 48 : U32)),
        Bool.pick(Maybe<&2, Aq>, U32.is_eq(c, 46), aq.dot(p, d, v), None{}))

def aq.end(q: Aq) -> Bool:
  match q:
    case Aq{+p, +d, +v, z}:
      Bool.and(Bool.and(U32.is_eq(p, 3), U32.is_gt(d, 0)), U32.is_le(v, 255))

def aq.go(cs: List<&2, U32>, m: Maybe<&2, Aq>) -> Bool:
  match cs m:
    case _ None{}:
      False{}
    case Nil{} Some{q}:
      aq.end(q)
    case Con{+c, t} Some{q}:
      aq.go(t, aq.step(c, q))

def addr.ok(cs: List<&2, U32>, +port: U32) -> Bool:
  Bool.and(U32.is_le(port, 65535), aq.go(cs, Some{Aq{0, 0, 0, False{}}}))

# a connect under way: the host's own TCP.connect, in a computation of the
# host's own (it parks on the socket until the handshake ends, as the
# runtime parks the program's), its answer sent on ch
def conn.end(r: Result<&1, &1, Result<&1, &1, U32 & String, Socket>, Unit>) -> IO(Unit):
  match r:
    case Done{u}:
      IO.pure(Unit, Unit{})
    case Fail{Done{s}}:
      Socket.close(s)
    case Fail{Fail{e}}:
      IO.pure(Unit, Unit{})

def conn.go(ch: Chan(Result<&1, &1, U32 & String, Socket>), +host: String, +port: U32) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, Socket> <- TCP.connect(host, port)
    x : Result<&1, &1, Result<&1, &1, U32 & String, Socket>, Unit> <- Chan.send(Result<&1, &1, U32 & String, Socket>, ch, r)
    conn.end(x)

# TCP.connect (effs/tcp_connect.js): a bad address fails at once with
# EINVAL; else the connect parks its computation (on Linux even loopback's
# answers EINPROGRESS) until the host's answer comes
def net.connect(z: Bool, +host: String, +port: U32, kont: H.H, st: St, rs: Rs) -> IO(Er):
  match z:
    case False{}:
      er.go(h.fail(22, "Invalid argument"), st, rs)
    case True{}:
      do IO<Er>:
        +ch : Chan(Result<&1, &1, U32 & String, Socket>) <- Chan.new(Result<&1, &1, U32 & String, Socket>, 1)
        IO.spawn(Unit, conn.go(ch, host, port))
        return Er{EfPark{st.timer(st, Wt{INF(), kont, MoConn{ch}})}, rs}

# n: 130 TCP.listen, 133 TCP.connect, else (150) UDP.bind
def net.open.at(+n: U32, +cs: List<&2, U32>, +port: U32, kont: H.H, st: St, rs: Rs) -> IO(Er):
  match n:
    case 130:
      do IO<Er>:
        r : Result<&1, &1, U32 & String, Listener> <- TCP.listen(cps.str(cs), port)
        net.opened(res.lis(r), LIS(), st, rs)
    case 133:
      net.connect(addr.ok(cs, port), cps.str(cs), port, kont, st, rs)
    case _:
      do IO<Er>:
        r : Result<&1, &1, U32 & String, Socket> <- UDP.bind(cps.str(cs), port)
        net.opened(res.sock(r), SOCK(), st, rs)

def net.open(+n: U32, hm: Maybe<&2, List<&2, U32>>, p: Maybe<&2, U32>, kont: H.H, st: St, rs: Rs) -> IO(Er):
  match hm p:
    case Some{cs} Some{+port}:
      net.open.at(n, cs, port, kont, st, rs)
    case _ _:
      er.stuck("a socket opening got a host or a port not in normal form", rs)

# Socket.close, Listener.close
def net.close.at(t: Tk, st: St) -> IO(Er):
  match t:
    case Tk{HrSock{s}, rs}:
      do IO<Er>:
        Socket.close(s)
        er.go(UNIT(), st, rs)
    case Tk{HrLis{l}, rs}:
      do IO<Er>:
        Listener.close(l)
        er.go(UNIT(), st, rs)
    case Tk{x, rs}:
      er.go(UNIT(), st, rs)

def net.close(m: Maybe<&2, U32>, st: St, rs: Rs) -> IO(Er):
  match m:
    case None{}:
      er.stuck("a close got a handle that holds no socket", rs)
    case Some{+i}:
      net.close.at(rs.take(rs, i), st)

def m.str(m: Maybe<&2, List<&2, U32>>) -> String:
  cps.str(Maybe.default(&2, List<&2, U32>, m, Nil{}))

# the socket effects (130-161), their args the last one 0: TCP.listen 130,
# accept 131, try_accept 132, connect 133, send 134, try_send 135,
# send_bytes 136, try_send_bytes 137, recv 138, try_recv 139, recv_bytes
# 140, try_recv_bytes 141; UDP.bind 150, send_to 151, try_send_to 152,
# send_bytes_to 153, try_send_bytes_to 154, recv_from 155, try_recv_from
# 156, recv_bytes_from 157, try_recv_bytes_from 158; Socket.close 160,
# Listener.close 161. A receive of at most 0 bytes is tried at once (the
# host fails it with EINVAL), as recv_from_with checks it before parking.
def net.eff(+n: U32, +xs: List<&2, H.H>, +w: W.W, kont: H.H, st: St, rs: Rs) -> IO(Er):
  match n:
    case 131:
      net.slot(res.id(w, LIS(), arg(0n, xs)), True{}, NAccept{0}, False{}, 0, arg(0n, xs), kont, st, rs)
    case 132:
      net.slot(res.id(w, LIS(), arg(1n, xs)), True{}, NAccept{0}, True{}, m.u32(u32.of(w, arg(0n, xs))), arg(1n, xs), kont, st, rs)
    case 134:
      net.slot(res.id(w, SOCK(), arg(1n, xs)), False{}, NSend{0, net.utf8(m.u32s(str.of(w, arg(0n, xs))))}, False{}, 0, arg(1n, xs), kont, st, rs)
    case 135:
      net.slot(res.id(w, SOCK(), arg(2n, xs)), False{}, NSend{0, net.utf8(m.u32s(str.of(w, arg(1n, xs))))}, True{}, m.u32(u32.of(w, arg(0n, xs))), arg(2n, xs), kont, st, rs)
    case 136:
      net.slot(res.id(w, SOCK(), arg(1n, xs)), False{}, NSend{0, m.u32s(u32s.of(w, arg(0n, xs)))}, False{}, 0, arg(1n, xs), kont, st, rs)
    case 137:
      net.slot(res.id(w, SOCK(), arg(2n, xs)), False{}, NSend{0, m.u32s(u32s.of(w, arg(1n, xs)))}, True{}, m.u32(u32.of(w, arg(0n, xs))), arg(2n, xs), kont, st, rs)
    case 138:
      net.slot(res.id(w, SOCK(), arg(1n, xs)), False{}, NRecv{0, m.u32(u32.of(w, arg(0n, xs))), False{}}, False{}, 0, arg(1n, xs), kont, st, rs)
    case 139:
      net.slot(res.id(w, SOCK(), arg(2n, xs)), False{}, NRecv{0, m.u32(u32.of(w, arg(1n, xs))), False{}}, True{}, m.u32(u32.of(w, arg(0n, xs))), arg(2n, xs), kont, st, rs)
    case 140:
      net.slot(res.id(w, SOCK(), arg(1n, xs)), False{}, NRecv{0, m.u32(u32.of(w, arg(0n, xs))), True{}}, False{}, 0, arg(1n, xs), kont, st, rs)
    case 141:
      net.slot(res.id(w, SOCK(), arg(2n, xs)), False{}, NRecv{0, m.u32(u32.of(w, arg(1n, xs))), True{}}, True{}, m.u32(u32.of(w, arg(0n, xs))), arg(2n, xs), kont, st, rs)
    case 151:
      net.slot(res.id(w, SOCK(), arg(3n, xs)), False{}, NSendTo{0, m.str(str.of(w, arg(2n, xs))), m.u32(u32.of(w, arg(1n, xs))), net.utf8(m.u32s(str.of(w, arg(0n, xs)))), arg(0n, xs)}, False{}, 0, arg(3n, xs), kont, st, rs)
    case 152:
      net.slot(res.id(w, SOCK(), arg(4n, xs)), False{}, NSendTo{0, m.str(str.of(w, arg(3n, xs))), m.u32(u32.of(w, arg(2n, xs))), net.utf8(m.u32s(str.of(w, arg(1n, xs)))), arg(1n, xs)}, True{}, m.u32(u32.of(w, arg(0n, xs))), arg(4n, xs), kont, st, rs)
    case 153:
      net.slot(res.id(w, SOCK(), arg(3n, xs)), False{}, NSendTo{0, m.str(str.of(w, arg(2n, xs))), m.u32(u32.of(w, arg(1n, xs))), m.u32s(u32s.of(w, arg(0n, xs))), arg(0n, xs)}, False{}, 0, arg(3n, xs), kont, st, rs)
    case 154:
      net.slot(res.id(w, SOCK(), arg(4n, xs)), False{}, NSendTo{0, m.str(str.of(w, arg(3n, xs))), m.u32(u32.of(w, arg(2n, xs))), m.u32s(u32s.of(w, arg(1n, xs))), arg(1n, xs)}, True{}, m.u32(u32.of(w, arg(0n, xs))), arg(4n, xs), kont, st, rs)
    case 155:
      +max = m.u32(u32.of(w, arg(0n, xs)))
      net.slot(res.id(w, SOCK(), arg(1n, xs)), U32.is_ne(max, 0), NRecvFrom{0, max, False{}}, False{}, 0, arg(1n, xs), kont, st, rs)
    case 156:
      +max = m.u32(u32.of(w, arg(1n, xs)))
      net.slot(res.id(w, SOCK(), arg(2n, xs)), U32.is_ne(max, 0), NRecvFrom{0, max, False{}}, True{}, m.u32(u32.of(w, arg(0n, xs))), arg(2n, xs), kont, st, rs)
    case 157:
      +max = m.u32(u32.of(w, arg(0n, xs)))
      net.slot(res.id(w, SOCK(), arg(1n, xs)), U32.is_ne(max, 0), NRecvFrom{0, max, True{}}, False{}, 0, arg(1n, xs), kont, st, rs)
    case 158:
      +max = m.u32(u32.of(w, arg(1n, xs)))
      net.slot(res.id(w, SOCK(), arg(2n, xs)), U32.is_ne(max, 0), NRecvFrom{0, max, True{}}, True{}, m.u32(u32.of(w, arg(0n, xs))), arg(2n, xs), kont, st, rs)
    case 160:
      net.close(res.id(w, SOCK(), arg(0n, xs)), st, rs)
    case 161:
      net.close(res.id(w, LIS(), arg(0n, xs)), st, rs)
    case _:
      net.open(n, str.of(w, arg(1n, xs)), u32.of(w, arg(0n, xs)), kont, st, rs)

# Audio (effs/audio_*.js): the JS lane `bend FILE` runs opens no device. An
# Audio is its rate, the frames queued and the time at which they were
# counted (in units of 1/rate ms, so at + drained * 1000 / rate is exact);
# a write counts the frames the device would have drained since, then
# queues the new ones if the ring (4096 frames) holds them.
def AUD() -> String:
  "bendbis.audio"

def RING() -> Nat:
  4096n

def aud.open.at(bad: Bool, +rate: U32, st: St, rs: Rs) -> IO(Er):
  match bad:
    case True{}:
      er.go(h.fail(22, "Invalid argument"), st, rs)
    case False{}:
      do IO<Er>:
        +now : Nat <- IO.now()
        net.slot2(rs.add(rs, HrAud{rate, 0n, Nat.mul(now, U32.to_nat(rate))}), AUD(), st)

def aud.open(m: Maybe<&2, U32>, st: St, rs: Rs) -> IO(Er):
  match m:
    case None{}:
      er.stuck("Audio.open got a rate that is not a U32 in normal form", rs)
    case Some{+rate}:
      aud.open.at(Bool.or(U32.is_lt(rate, 8000), U32.is_gt(rate, 192000)), rate, st, rs)

# audio_write at now (in 1/rate ms) of n samples
# (the frames queued after it, the Audio)
def aud.put(+rate: U32, +q: Nat, +at: Nat, +n: Nat, +now: Nat) -> Nat & Hr:
  +d = Nat.div(Nat.sub(now, at), 1000n)
  +q1 = Nat.sub(q, d)
  +at1 = Bool.pick(Nat, Bool.or(Nat.is_eq(q1, 0n), U32.is_eq(rate, 0)), now, Nat.add(at, Nat.mul(d, 1000n)))
  +fit = Bool.and(Nat.is_le(n, Nat.mul(RING(), 2n)), Nat.is_le(Nat.add(q1, Nat.div(n, 2n)), RING()))
  +q2 = Bool.pick(Nat, fit, Nat.add(q1, Nat.div(n, 2n)), q1)
  (q2, HrAud{rate, q2, at1})

def aud.back(+i: U32, r: Nat & Hr, st: St, rs: Rs) -> IO(Er):
  (q, x) = r
  er.go(h.pair(h.hand(AUD(), i), h.u32(U32.from_nat(q))), st, rs.put(rs, i, x))

def aud.write.at(t: Tk, +i: U32, +n: Nat, st: St) -> IO(Er):
  match t:
    case Tk{HrAud{+rate, +q, +at}, rs}:
      do IO<Er>:
        +now : Nat <- IO.now()
        aud.back(i, aud.put(rate, q, at, n, Nat.mul(now, U32.to_nat(rate))), st, rs)
    case Tk{x, rs}:
      er.stuck("an audio operation got a handle that holds no audio", rs.put(rs, i, x))

def aud.write(m: Maybe<&2, U32>, fs: Maybe<&2, List<&2, U32>>, st: St, rs: Rs) -> IO(Er):
  match m fs:
    case Some{+i} Some{xs}:
      aud.write.at(rs.take(rs, i), i, List.length(&2, U32, xs), st)
    case _ _:
      er.stuck("Audio.write got no audio, or samples that are not F32s in normal form", rs)

def aud.close.at(t: Tk, +i: U32, st: St) -> IO(Er):
  match t:
    case Tk{HrAud{rate, q, at}, rs}:
      er.go(UNIT(), st, rs)
    case Tk{x, rs}:
      er.stuck("an audio operation got a handle that holds no audio", rs.put(rs, i, x))

def aud.close(m: Maybe<&2, U32>, st: St, rs: Rs) -> IO(Er):
  match m:
    case None{}:
      er.stuck("Audio.close got no audio", rs)
    case Some{+i}:
      aud.close.at(rs.take(rs, i), i, st)

# Audio.open 170 (rate), Audio.write 171 (audio, samples), Audio.close 172
# (audio); their args the last one 0
def aud.eff(+n: U32, +xs: List<&2, H.H>, +w: W.W, st: St, rs: Rs) -> IO(Er):
  match n:
    case 170:
      aud.open(u32.of(w, arg(0n, xs)), st, rs)
    case 171:
      aud.write(res.id(w, AUD(), arg(1n, xs)), f32s.of(w, arg(0n, xs)), st, rs)
    case _:
      aud.close(res.id(w, AUD(), arg(0n, xs)), st, rs)

# the resource effects: File's (100-110), Process.run (120), the sockets'
# (130-161), Audio's (170-172)
def res.eff.lo(+n: U32, +xs: List<&2, H.H>, +w: W.W, st: St, rs: Rs) -> IO(Er):
  match n:
    case 100:
      file.open(str.of(w, arg(1n, xs)), str.of(w, arg(0n, xs)), st, rs)
    case 101:
      file.open_bytes(u32s.of(w, arg(1n, xs)), str.of(w, arg(0n, xs)), st, rs)
    case 120:
      proc.run(str.of(w, arg(4n, xs)), strs.of(w, arg(3n, xs)), str.of(w, arg(2n, xs)), m.u32(u32.of(w, arg(1n, xs))), m.u32(u32.of(w, arg(0n, xs))), st, rs)
    case _:
      file.eff(n, xs, w, st, rs)

def res.eff.at(z: Bool, +n: U32, +xs: List<&2, H.H>, +w: W.W, kont: H.H, st: St, rs: Rs) -> IO(Er):
  match z:
    case True{}:
      net.eff(n, xs, w, kont, st, rs)
    case False{}:
      res.eff.lo(n, xs, w, st, rs)

def res.eff.hi(z: Bool, +n: U32, +xs: List<&2, H.H>, +w: W.W, kont: H.H, st: St, rs: Rs) -> IO(Er):
  match z:
    case True{}:
      aud.eff(n, xs, w, st, rs)
    case False{}:
      res.eff.at(U32.is_ge(n, 130), n, xs, w, kont, st, rs)

def res.eff(+n: U32, +xs: List<&2, H.H>, +w: W.W, kont: H.H, st: St, rs: Rs) -> IO(Er):
  res.eff.hi(U32.is_ge(n, 170), n, xs, w, kont, st, rs)

# IO.args_bytes (effs/args.js): each of IO.args's Strings as io_bytes
# writes it (the JS lane's args come decoded, so its bytes are their UTF-8)
def args.bytes(xs: List<String>) -> H.H:
  match xs:
    case Nil{}:
      H.HCtr{"Nil", Nil{}, C.NoSp{}}
    case Con{x, t}:
      H.HCtr{"Con", [h.u32s(net.utf8(str.cps(x))), args.bytes(t)], C.NoSp{}}

# The effects
# -----------

# Windows (effs/window_*.js): the JS lane `bend FILE` runs has no display,
# so Window.open fails (after its own checks of the title and the size),
# and no Window ever exists; the rest answer as their JS twins do
def has.nul(cs: List<&2, U32>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{c, t}:
      Bool.or(U32.is_eq(c, 0), has.nul(t))

def win.size.bad(+w: U32, +h: U32) -> Bool:
  Bool.or(Bool.or(U32.is_lt(w, 1), U32.is_lt(h, 1)), Bool.or(U32.is_gt(w, 16384), U32.is_gt(h, 16384)))

# io_fail(code): its strerror (glibc's, as bun:ffi reads it on Linux)
def win.open.at(+nul: Bool, +bad: Bool) -> H.H:
  Bool.pick(H.H, nul, h.fail(84, "Invalid or incomplete multibyte or wide character"),
    Bool.pick(H.H, bad, h.fail(22, "Invalid argument"),
      h.fail(95, "Window.open: no display (build a native binary with bend <file> -o <out> and run it from a desktop session)")))

def win.open(t: Maybe<&2, List<&2, U32>>, +w: U32, +h: U32, st: St) -> IO(Ef):
  match t:
    case None{}:
      stuck("Window.open got a title that is not a String in normal form")
    case Some{cs}:
      go(win.open.at(has.nul(cs), win.size.bad(w, h)), st)

type Ec is Data:
  Ec{k: String, n: U32}

# each effect's code: under 100 the run's own, from 100 the host resources'
def eff.tbl() -> List<&2, Ec>:
  [Ec{"IO.print", 1}, Ec{"IO.write", 2}, Ec{"IO.print_err", 3}, Ec{"IO.args", 4},
   Ec{"IO.get_env", 5}, Ec{"IO.now", 6}, Ec{"IO.random_u32", 7}, Ec{"IO.thread_count", 8},
   Ec{"IO.spawn", 9}, Ec{"IO.sleep", 10}, Ec{"Chan.new", 11}, Ec{"Chan.send", 21},
   Ec{"Chan.recv", 22}, Ec{"Chan.try_send", 23}, Ec{"Chan.try_recv", 24}, Ec{"Chan.close", 25},
   Ec{"Window.open", 30}, Ec{"Window.frame", 31}, Ec{"Window.set_title", 32}, Ec{"Window.grab", 33},
   Ec{"Window.fullscreen", 34}, Ec{"Window.close", 35},
   Ec{"File.open", 100}, Ec{"File.open_bytes", 101}, Ec{"File.read", 102}, Ec{"File.read_line", 103},
   Ec{"File.read_bytes", 104}, Ec{"File.read_at", 105}, Ec{"File.size", 106}, Ec{"File.write", 107},
   Ec{"File.write_bytes", 108}, Ec{"File.write_at", 109}, Ec{"File.close", 110},
   Ec{"Process.run", 120},
   Ec{"TCP.listen", 130}, Ec{"TCP.accept", 131}, Ec{"TCP.try_accept", 132}, Ec{"TCP.connect", 133},
   Ec{"TCP.send", 134}, Ec{"TCP.try_send", 135}, Ec{"TCP.send_bytes", 136}, Ec{"TCP.try_send_bytes", 137},
   Ec{"TCP.recv", 138}, Ec{"TCP.try_recv", 139}, Ec{"TCP.recv_bytes", 140}, Ec{"TCP.try_recv_bytes", 141},
   Ec{"UDP.bind", 150}, Ec{"UDP.send_to", 151}, Ec{"UDP.try_send_to", 152}, Ec{"UDP.send_bytes_to", 153},
   Ec{"UDP.try_send_bytes_to", 154}, Ec{"UDP.recv_from", 155}, Ec{"UDP.try_recv_from", 156},
   Ec{"UDP.recv_bytes_from", 157}, Ec{"UDP.try_recv_bytes_from", 158},
   Ec{"Socket.close", 160}, Ec{"Listener.close", 161},
   Ec{"Audio.open", 170}, Ec{"Audio.write", 171}, Ec{"Audio.close", 172}, Ec{"IO.args_bytes", 12}]

def eff.find(t: List<&2, Ec>, +k: String) -> U32:
  match t:
    case Nil{}:
      0
    case Con{Ec{+e, +n}, r}:
      Bool.pick(U32, String.eq(e, k), n, eff.find(r, k))

def eff.code(+k: String) -> U32:
  eff.find(eff.tbl(), k)

def eff.at(+n: U32, +k: String, +xs: List<&2, H.H>, kont: H.H, +w: W.W, +st: St) -> IO(Ef):
  match n:
    case 1:
      eff.text(txt.of(w, arg(0n, xs)), k, 1, st)
    case 2:
      eff.text(txt.of(w, arg(0n, xs)), k, 0, st)
    case 3:
      eff.text(txt.of(w, arg(0n, xs)), k, 2, st)
    case 4:
      do IO<Ef>:
        a : List<String> <- IO.args()
        go(h.list(List.tail(&1, String, a)), st)
    case 5:
      eff.env(str.of(w, arg(0n, xs)), st)
    case 6:
      do IO<Ef>:
        t : Nat <- IO.now()
        go(H.HNat{U32.from_nat(Nat.sub(t, st.t0(st))), C.NoSp{}}, st)
    case 7:
      do IO<Ef>:
        r : Result<&1, &1, U32 & String, U32> <- IO.random_u32()
        go(h.res(res.u32(r)), st)
    case 8:
      go(h.u32(1), st)
    case 12:
      do IO<Ef>:
        a : List<String> <- IO.args()
        go(args.bytes(List.tail(&1, String, a)), st)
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
    case 30:
      win.open(str.of(w, arg(2n, xs)), Maybe.default(&2, U32, u32.of(w, arg(1n, xs)), 0), Maybe.default(&2, U32, u32.of(w, arg(0n, xs)), 0), st)
    case 31:
      go(h.pair(arg(1n, xs), h.pair(arg(0n, xs), h.ctr0("Nil"))), st)
    case 32:
      go(arg(1n, xs), st)
    case 33:
      go(arg(1n, xs), st)
    case 34:
      go(h.pair(arg(1n, xs), h.fail(95, "Window.fullscreen: build a native binary and run it from a desktop session")), st)
    case 35:
      go(UNIT(), st)
    case _:
      stuck("no effect registers " ++ k ++ " yet (milestone 4b)")

def eff.go(z: Bool, +n: U32, +k: String, +xs: List<&2, H.H>, kont: H.H, +w: W.W, st: St, rs: Rs) -> IO(Er):
  match z:
    case True{}:
      res.eff(n, xs, w, kont, st, rs)
    case False{}:
      do IO<Er>:
        e : Ef <- eff.at(n, k, xs, kont, w, st)
        return Er{e, rs}

def eff.run(+k: String, +xs: List<&2, H.H>, kont: H.H, +w: W.W, st: St, rs: Rs) -> IO(Er):
  +n = eff.code(k)
  eff.go(U32.is_ge(n, 100), n, k, xs, kont, w, st, rs)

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

# a stuck program: the run's fail-stop it holds, or bendbis's word for it
def stuck.at(m: Maybe<&2, String>, +tm: C.Tm) -> IO(Cur):
  match m:
    case Some{k}:
      say.end(k, 1)
    case None{}:
      say.end("bendbis: main's IO program is stuck at " ++ S.term.show(S.NoFl{}, tm, 0, Nil{}), 1)

def stuck.end(+tm: C.Tm) -> IO(Cur):
  stuck.at(fail.of(tm), tm)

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
def halt(m: Sv, c: Maybe<&2, U32>) -> IO(Cur):
  match m:
    case SvNo{}:
      say.end("bendbis: IO.die got a message that is not a String in normal form", 1)
    case SvFail{e}:
      say.end(e, 1)
    case SvOk{cs}:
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
# Wait{rest}, its waiter gone from the row (a socket's wait is no timer:
# sc asks it, and it never comes here; were it to, it stays parked)
def due.one(t: Wt, +st: St) -> St:
  match t:
    case Wt{at, k, MoUnit{}}:
      st.push(st, W.ap(k, UNIT(), C.NoSp{}), 0)
    case Wt{at, k, MoLate{+rid, +wid, rest}}:
      st.push(due.drop(st.row(st, rid), wid, st), W.ap(k, h.ctr1("Wait", rest), C.NoSp{}), 0)
    case Wt{+at, k, MoFd{op, +tr, +hand}}:
      st.timer(st, Wt{at, k, MoFd{op, tr, hand}})
    case Wt{+at, k, MoConn{+ch}}:
      st.timer(st, Wt{at, k, MoConn{ch}})

def st.waits(st: St) -> List<&2, Wt>:
  match st:
    case St{rs, live, ws, ows, n, look, ids, t0}:
      ws

def st.waits.set(st: St, ws: List<&2, Wt>) -> St:
  match st:
    case St{runs, +live, w0, ows, +n, +look, +ids, +t0}:
      St{runs, live, ws, ows, n, look, ids, t0}

# a step's answer: where the run is, and the host resources
type Sr is Type:
  Sr{c: Cur, rs: Rs}

def sr.io(c: IO(Cur), rs: Rs) -> IO(Sr):
  do IO<Sr>:
    c2 : Cur <- c
    return Sr{c2, rs}

# the run's state and the host resources, between two steps
type Sw is Type:
  Sw{st: St, rs: Rs}

def sr.top(sw: Sw) -> Sr:
  match sw:
    case Sw{st, rs}:
      Sr{CTop{st.tick(st)}, rs}

# io_wait's end, at now: the waits in order (ks those kept so far,
# reversed). A timer due by now answers; a socket's operation is asked
# again, and answers when it goes through, or (a try_ past its deadline)
# with Wait{rest}; the rest stay, in their order
type Sk is Type:
  Sk{ks: List<&2, Wt>, st: St, rs: Rs}

def sc.tm(z: Bool, +t: Wt, ks: List<&2, Wt>, st: St, rs: Rs) -> Sk:
  match z:
    case True{}:
      Sk{ks, due.one(t, st), rs}
    case False{}:
      Sk{t <> ks, st, rs}

def sc.late(z: Bool, +at: Nat, k: H.H, +tr: Bool, +hand: H.H, rest: H.H, op: No, ks: List<&2, Wt>, st: St, rs: Rs) -> Sk:
  match z:
    case True{}:
      Sk{ks, st.push(st, W.ap(k, h.pair(hand, h.ctr1("Wait", rest)), C.NoSp{}), 0), rs}
    case False{}:
      Sk{Wt{at, k, MoFd{op, tr, hand}} <> ks, st, rs}

def sc.fd(a: At, +at: Nat, k: H.H, +tr: Bool, +hand: H.H, ks: List<&2, Wt>, +now: Nat, st: St) -> Sk:
  match a:
    case At{AdDone{x}, rs}:
      Sk{ks, st.push(st, W.ap(k, net.ans(tr, hand, x), C.NoSp{}), 0), rs}
    case At{AdWait{rest, op}, rs}:
      sc.late(Nat.is_le(at, now), at, k, tr, hand, rest, op, ks, st, rs)

# a connect's answer: the socket in a fresh slot, or the host's failure
# (the channel is bendbis's and never shut, so it never answers None{})
def sc.sock(r: U32 & Rs, k: H.H, ks: List<&2, Wt>, st: St) -> Sk:
  (j, rs) = r
  Sk{ks, st.push(st, W.ap(k, h.done(h.hand(SOCK(), j)), C.NoSp{}), 0), rs}

def sc.conn(p: Poll<&1, &1, Maybe<&1, Result<&1, &1, U32 & String, Socket>>, Unit>, +at: Nat, k: H.H, +ch: Chan(Result<&1, &1, U32 & String, Socket>), ks: List<&2, Wt>, st: St, rs: Rs) -> Sk:
  match p:
    case Ready{Some{Done{s}}}:
      sc.sock(rs.add(rs, HrSock{s}), k, ks, st)
    case Ready{Some{Fail{(c, m)}}}:
      Sk{ks, st.push(st, W.ap(k, h.fail(c, m), C.NoSp{}), 0), rs}
    case Ready{None{}}:
      Sk{Wt{at, k, MoConn{ch}} <> ks, st, rs}
    case Wait{u}:
      Sk{Wt{at, k, MoConn{ch}} <> ks, st, rs}

# one wait asked
def sc.step(t: Wt, ks: List<&2, Wt>, +now: Nat, st: St, rs: Rs) -> IO(Sk):
  match t:
    case Wt{+at, k, MoConn{+ch}}:
      do IO<Sk>:
        p : Poll<&1, &1, Maybe<&1, Result<&1, &1, U32 & String, Socket>>, Unit> <- Chan.try_recv(Result<&1, &1, U32 & String, Socket>, ch, 0)
        return sc.conn(p, at, k, ch, ks, st, rs)
    case Wt{+at, k, MoFd{op, +tr, +hand}}:
      do IO<Sk>:
        a : At <- attempt(op, rs)
        return sc.fd(a, at, k, tr, hand, ks, now, st)
    case Wt{+at, k, MoUnit{}}:
      IO.pure(Sk, sc.tm(Nat.is_le(at, now), Wt{at, k, MoUnit{}}, ks, st, rs))
    case Wt{+at, k, MoLate{+rid, +wid, rest}}:
      IO.pure(Sk, sc.tm(Nat.is_le(at, now), Wt{at, k, MoLate{rid, wid, rest}}, ks, st, rs))

def sc(ws: List<&2, Wt>, +now: Nat, s: Sk) -> IO(Sw):
  match ws s:
    case Nil{} Sk{ks, st, rs}:
      IO.pure(Sw, Sw{st.waits.set(st, List.reverse(&2, Wt, ks)), rs})
    case Con{t, r} Sk{ks, st, rs}:
      do IO<Sw>:
        s2 : Sk <- sc.step(t, ks, now, st, rs)
        sc(r, now, s2)

def wait.scan(st: St, rs: Rs, +now: Nat) -> IO(Sw):
  match st:
    case St{runs, +live, ws, ows, +n, +look, +ids, +t0}:
      sc(ws, now, Sk{Nil{}, St{runs, live, Nil{}, ows, n, look, ids, t0}, rs})

def wt.fd(t: Wt) -> Bool:
  match t:
    case Wt{at, k, MoFd{op, tr, hand}}:
      True{}
    case Wt{at, k, MoConn{ch}}:
      True{}
    case Wt{at, k, mo}:
      False{}

def has.fd(ts: List<&2, Wt>) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, r}:
      Bool.or(wt.fd(t), has.fd(r))

# nothing to run: done, every computation waits on a channel, or io_wait
# blocks: with no socket waiting, the first timer is slept for; with one,
# the waits are asked, and if none answers, asked again after a nap of 1
# ms at most (select's wait, by turns)
def idle.nap(sw: Sw, +soon: Nat, +t0: Nat) -> IO(Sr):
  match sw:
    case Sw{St{Nil{}, +live, ws, ows, +n, +look, +ids, +tz}, rs}:
      +d = Nat.sub(soon, t0)
      do IO<Sr>:
        IO.sleep(U32.from_nat(Bool.pick(Nat, Nat.is_le(d, 1n), d, 1n)))
        return sr.top(Sw{St{Nil{}, live, ws, ows, n, look, ids, tz}, rs})
    case sw:
      IO.pure(Sr, sr.top(sw))

def idle.go(z: Bool, +soon: Nat, st: St, rs: Rs) -> IO(Sr):
  match z:
    case False{}:
      do IO<Sr>:
        t0 : Nat <- IO.now()
        IO.sleep(U32.from_nat(Nat.sub(soon, t0)))
        +t1 : Nat <- IO.now()
        sw : Sw <- wait.scan(st, rs, t1)
        return sr.top(sw)
    case True{}:
      do IO<Sr>:
        +t0 : Nat <- IO.now()
        sw : Sw <- wait.scan(st, rs, t0)
        idle.nap(sw, soon, t0)

def idle.wait(ts: List<&2, Wt>, st: St, rs: Rs) -> IO(Sr):
  match ts:
    case Nil{}:
      sr.io(say.end("bend: deadlock: every computation waits on a channel", 1), rs)
    case Con{+t, +r}:
      idle.go(has.fd(t <> r), wt.at(t), st, rs)

def idle(z: Bool, +st: St, rs: Rs) -> IO(Sr):
  match z:
    case True{}:
      sr.io(end(0), rs)
    case False{}:
      idle.wait(st.waits(st), st, rs)

# every 64th turn of the loop, the waits are asked (io_wait, not blocking),
# at most every 10 ms unless the first is due
def poll.at(z: Bool, +now: Nat, st: St, rs: Rs) -> IO(Sw):
  match z st:
    case True{} St{runs, +live, ws, ows, +n, +look, +ids, +t0}:
      wait.scan(St{runs, live, ws, ows, n, Nat.add(now, 10n), ids, t0}, rs, now)
    case False{} st:
      IO.pure(Sw, Sw{st, rs})

def poll.due(ts: List<&2, Wt>, +now: Nat) -> Bool:
  match ts:
    case Con{t, r}:
      Nat.is_le(wt.at(t), now)
    case Nil{}:
      False{}

def poll.now(st: St, rs: Rs, +now: Nat) -> IO(Sw):
  match st:
    case St{runs, +live, +ws, ows, +n, +look, +ids, +t0}:
      poll.at(Bool.or(Nat.is_le(look, now), poll.due(ws, now)), now, St{runs, live, ws, ows, n, look, ids, t0}, rs)

def poll(z: Bool, st: St, rs: Rs) -> IO(Sw):
  match z:
    case True{}:
      do IO<Sw>:
        +now : Nat <- IO.now()
        poll.now(st, rs, now)
    case False{}:
      IO.pure(Sw, Sw{st, rs})

def has(ts: List<&2, Wt>) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, r}:
      True{}

# a computation's turn: its next op, 64 effects to go
def turn.of(st: St, +w: W.W) -> Cur:
  match st:
    case St{Con{t, rs}, +live, ws, ows, +n, +look, +ids, +t0}:
      COp{op.of(w, t), 64, St{rs, live, ws, ows, n, look, ids, t0}}
    case st:
      CTop{st}

def sr.turn(sw: Sw, +w: W.W) -> Sr:
  match sw:
    case Sw{st, rs}:
      Sr{turn.of(st, w), rs}

def top.run(st: St, rs: Rs, +w: W.W) -> IO(Sr):
  match st:
    case St{runs, +live, +ws, ows, +n, +look, +ids, +t0}:
      do IO<Sr>:
        sw : Sw <- poll(Bool.and(U32.is_eq(U32.and(n, 63), 0), has(ws)), St{runs, live, ws, ows, n, look, ids, t0}, rs)
        return sr.turn(sw, w)

def top(st: St, rs: Rs, +w: W.W) -> IO(Sr):
  match st:
    case St{Nil{}, +live, ws, ows, +n, +look, +ids, +t0}:
      idle(U32.is_eq(live, 0), St{Nil{}, live, ws, ows, n, look, ids, t0}, rs)
    case st:
      top.run(st, rs, w)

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

def sr.of(er: Er, +w: W.W, kont: H.H, +left: U32) -> Sr:
  match er:
    case Er{e, rs}:
      Sr{next(e, w, kont, left), rs}

def step.op(op: Op, +left: U32, st: St, rs: Rs, +w: W.W) -> IO(Sr):
  match op:
    case OpDone{x}:
      IO.pure(Sr, Sr{CTop{st.tick(st.ret(st))}, rs})
    case OpHalt{c, m}:
      sr.io(halt(txt.of(w, m), u32.of(w, c)), rs)
    case OpExit{c}:
      sr.io(code(u32.of(w, c)), rs)
    case OpEff{+k, +xs, +kont}:
      do IO<Sr>:
        er : Er <- eff.run(k, xs, kont, w, st, rs)
        return sr.of(er, w, kont, left)
    case OpStuck{t}:
      sr.io(stuck.end(nf(w, t)), rs)

# one step: the loop's top, or one op of a turn
def step(c: Cur, rs: Rs, +w: W.W) -> IO(Sr):
  match c:
    case CEnd{+rc}:
      IO.pure(Sr, Sr{CEnd{rc}, rs})
    case CTop{st}:
      top(st, rs, w)
    case COp{op, +left, st}:
      step.op(op, left, st, rs, w)

# the run, a step a unit of fuel (a run is bounded, as Bend's loops are);
# at its end the resources still open are the host's to close, as a
# process's are at its exit
def loop(fuel: Nat, s: Sr, +w: W.W) -> IO(U32):
  match fuel s:
    case _ Sr{CEnd{+rc}, rs}:
      IO.pure(U32, rc)
    case 0n _:
      do IO<U32>:
        IO.print_err("bendbis: the run took more than 2^32 - 1 steps")
        return 1
    case 1n+p Sr{c, rs}:
      do IO<U32>:
        s2 : Sr <- step(c, rs, w)
        loop(p, s2, w)

# runs the program p (main's value) in the book w; its exit code
def run(+w: W.W, p: H.H) -> IO(U32):
  do IO<U32>:
    +t0 : Nat <- IO.now()
    loop(4294967295n, Sr{CTop{st.new(start(p), t0)}, Rs{0, Nil{}}}, w)

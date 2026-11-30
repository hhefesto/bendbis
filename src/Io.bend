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

# Effects
# -------

# what an effect answers: its value (and the computations it started), or
# the end of the run with an exit code (its message already said)
type Ef is Data:
  EfGo{x: H.H, news: List<&2, H.H>}
  EfEnd{rc: U32}

def go(x: H.H) -> IO(Ef):
  IO.pure(Ef, EfGo{x, Nil{}})

def stuck(+what: String) -> IO(Ef):
  do IO<Ef>:
    IO.print_err("bendbis: " ++ what)
    return EfEnd{1}

# nl: 0 IO.write, 1 IO.print, 2 IO.print_err
def eff.say(+nl: U32, s: String) -> IO(Ef):
  match nl:
    case 0:
      do IO<Ef>:
        IO.write(s)
        go(UNIT())
    case 1:
      do IO<Ef>:
        IO.write(s ++ "\n")
        go(UNIT())
    case _:
      do IO<Ef>:
        IO.print_err(s)
        go(UNIT())

def eff.text(m: Maybe<&2, List<&2, U32>>, +k: String, +nl: U32) -> IO(Ef):
  match m:
    case None{}:
      stuck(k ++ " got a text that is not a String in normal form")
    case Some{cs}:
      eff.say(nl, cps.str(cs))

def arg0(xs: List<&2, H.H>) -> H.H:
  match xs:
    case Con{x, t}:
      x
    case Nil{}:
      H.HHol{"bendbis: an effect with no argument", C.NoSp{}}

def eff.env(m: Maybe<&2, List<&2, U32>>) -> IO(Ef):
  match m:
    case None{}:
      stuck("IO.get_env got a name that is not a String in normal form")
    case Some{cs}:
      do IO<Ef>:
        r : Result<&1, &1, U32 & String, String> <- IO.get_env(cps.str(cs))
        go(h.res(res.str(r)))

def eff.code(+k: String) -> U32:
  Bool.pick(U32, String.eq(k, "IO.print"), 1, Bool.pick(U32, String.eq(k, "IO.write"), 2, Bool.pick(U32, String.eq(k, "IO.print_err"), 3, Bool.pick(U32, String.eq(k, "IO.args"), 4, Bool.pick(U32, String.eq(k, "IO.get_env"), 5, Bool.pick(U32, String.eq(k, "IO.now"), 6, Bool.pick(U32, String.eq(k, "IO.random_u32"), 7, Bool.pick(U32, String.eq(k, "IO.thread_count"), 8, Bool.pick(U32, String.eq(k, "IO.spawn"), 9, 0)))))))))

def eff.at(+n: U32, +k: String, xs: List<&2, H.H>, +w: W.W) -> IO(Ef):
  match n:
    case 1:
      eff.text(str.of(w, arg0(xs)), k, 1)
    case 2:
      eff.text(str.of(w, arg0(xs)), k, 0)
    case 3:
      eff.text(str.of(w, arg0(xs)), k, 2)
    case 4:
      do IO<Ef>:
        a : List<String> <- IO.args()
        go(h.list(List.tail(&1, String, a)))
    case 5:
      eff.env(str.of(w, arg0(xs)))
    case 6:
      do IO<Ef>:
        t : Nat <- IO.now()
        go(H.HNat{U32.from_nat(t), C.NoSp{}})
    case 7:
      do IO<Ef>:
        r : Result<&1, &1, U32 & String, U32> <- IO.random_u32()
        go(h.res(res.u32(r)))
    case 8:
      go(h.u32(1))
    case 9:
      IO.pure(Ef, EfGo{UNIT(), [start(arg0(xs))]})
    case _:
      stuck("no effect registers " ++ k ++ " yet (milestone 4b)")

def eff.run(+k: String, xs: List<&2, H.H>, +w: W.W) -> IO(Ef):
  eff.at(eff.code(k), k, xs, w)

# The run
# -------

# the computations waiting their turn, and how many have not returned
type St is Data:
  St{runs: List<&2, H.H>, live: U32}

def st.len(ts: List<&2, H.H>) -> U32:
  match ts:
    case Nil{}:
      0
    case Con{t, r}:
      (1 + st.len(r) : U32)

def st.push(st: St, ts: List<&2, H.H>, +fresh: U32) -> St:
  match st:
    case St{rs, +n}:
      St{List.append(&2, H.H, rs, ts), (n + fresh : U32)}

def st.ret(st: St) -> St:
  match st:
    case St{rs, +n}:
      St{rs, (n - 1 : U32)}

# where the run is: ended with an exit code, between two computations, or
# in one's slice with left effects to go before the next one's turn
type Cur is Data:
  CEnd{rc: U32}
  CNext{st: St}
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

# nothing to run: done, or every computation waits
def idle(z: Bool) -> IO(Cur):
  match z:
    case True{}:
      end(0)
    case False{}:
      say.end("bend: deadlock: every computation waits on a channel", 1)

# after an effect: its answer goes to the continuation, in this slice or,
# the slice's 64 effects spent, at the back of the queue
def turn(z: Bool, +w: W.W, t: H.H, +left: U32, st: St) -> Cur:
  match z:
    case True{}:
      CNext{st.push(st, [t], 0)}
    case False{}:
      COp{op.of(w, t), (left - 1 : U32), st}

def next(e: Ef, +w: W.W, kont: H.H, +left: U32, st: St) -> Cur:
  match e:
    case EfEnd{+rc}:
      CEnd{rc}
    case EfGo{x, +news}:
      +n = st.len(news)
      turn(U32.is_eq(left, 1), w, W.ap(kont, x, C.NoSp{}), left, st.push(st, news, n))

def step.op(op: Op, +left: U32, st: St, +w: W.W) -> IO(Cur):
  match op:
    case OpDone{x}:
      IO.pure(Cur, CNext{st.ret(st)})
    case OpHalt{c, m}:
      halt(str.of(w, m), u32.of(w, c))
    case OpExit{c}:
      code(u32.of(w, c))
    case OpEff{+k, xs, kont}:
      do IO<Cur>:
        e : Ef <- eff.run(k, xs, w)
        return next(e, w, kont, left, st)
    case OpStuck{t}:
      say.end("bendbis: main's IO program is stuck at " ++ S.term.show(S.NoFl{}, nf(w, t), 0, Nil{}), 1)

def step.next(st: St, +w: W.W) -> IO(Cur):
  match st:
    case St{Nil{}, +n}:
      idle(U32.is_eq(n, 0))
    case St{Con{t, rs}, +n}:
      IO.pure(Cur, COp{op.of(w, t), 64, St{rs, n}})

# one step: at most one effect
def step(c: Cur, +w: W.W) -> IO(Cur):
  match c:
    case CEnd{+rc}:
      end(rc)
    case CNext{st}:
      step.next(st, w)
    case COp{op, +left, st}:
      step.op(op, left, st, w)

# the run, one step a unit of fuel (a run is bounded, as Bend's loops are)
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
  loop(4294967295n, CNext{St{[start(p)], 1}}, w)

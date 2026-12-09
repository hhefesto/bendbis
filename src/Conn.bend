import Base

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Conn: a program's TCP.connect under way (Io.bend's net.connect, and the
# wait MoConn the scheduler asks, sc.step): the host's own TCP.connect in a
# computation of the host's own (it parks on the socket until the handshake
# ends, as the runtime parks the program's), its answer sent on a channel.
#
# It is a module of its own so that a build can leave it out: a channel the
# scheduler keeps and asks again is a Chan shared, and a Chan (a law) is a
# type upstream's comp.ts cannot read its fields through. Its type facts
# then take the "open" fact, and with it every type the program binds is
# counted as shared (each constructor's fields get a count cell, each
# match a shared take): about a fifth of a check's time. bendbis-check
# (flake.nix) is this tree with ConnOff.bend in this module's place: the
# same program but for TCP.connect in a run, which it refuses. The check
# lane runs no program.

# a connect under way
type Cc is Data:
  Cc{ch: Chan(Result<&1, &1, U32 & String, Socket>)}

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

# host:port's connect, started
def cc.open(+host: String, +port: U32) -> IO(Cc):
  do IO<Cc>:
    +ch : Chan(Result<&1, &1, U32 & String, Socket>) <- Chan.new(Result<&1, &1, U32 & String, Socket>, 1)
    IO.spawn(Unit, conn.go(ch, host, port))
    return Cc{ch}

# a connect asked once: still under way, its socket, or the host's failure
# (a type of its own, so that Io.bend takes no Poll or pair apart: one
# taken apart there made comp.ts count pairs, and from them Array, as
# shared)
type Cr is Type:
  CrWait{c: Cc}
  CrSock{s: Socket}
  CrFail{code: U32, msg: String}

# a poll's answer (the channel is bendbis's and never shut, so it never
# answers None{}; were it to, the connect waits on)
def cr.of(p: Poll<&1, &1, Maybe<&1, Result<&1, &1, U32 & String, Socket>>, Unit>, ch: Chan(Result<&1, &1, U32 & String, Socket>)) -> Cr:
  match p:
    case Ready{Some{Done{s}}}:
      CrSock{s}
    case Ready{Some{Fail{(c, m)}}}:
      CrFail{c, m}
    case Ready{None{}}:
      CrWait{Cc{ch}}
    case Wait{u}:
      CrWait{Cc{ch}}

# the connect asked once, not waiting
def cc.poll(c: Cc) -> IO(Cr):
  match c:
    case Cc{+ch}:
      do IO<Cr>:
        p : Poll<&1, &1, Maybe<&1, Result<&1, &1, U32 & String, Socket>>, Unit> <- Chan.try_recv(Result<&1, &1, U32 & String, Socket>, ch, 0)
        return cr.of(p, ch)

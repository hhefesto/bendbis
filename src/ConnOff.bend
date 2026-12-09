import Base

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# ConnOff: Conn.bend's interface with no connect, for bendbis-check (the
# check lane's build, flake.nix: Io.bend imports this file in Conn.bend's
# place). No channel is kept, so comp.ts's type facts read every type of
# the program (Conn.bend says why that matters). A run's TCP.connect fails
# with EOPNOTSUPP and says so; a check runs nothing, so a check's answer is
# Conn.bend's build's.

type Cc is Data:
  Cc{}

def cc.open(+host: String, +port: U32) -> IO(Cc):
  IO.pure(Cc, Cc{})

type Cr is Type:
  CrWait{c: Cc}
  CrSock{s: Socket}
  CrFail{code: U32, msg: String}

def cc.poll(c: Cc) -> IO(Cr):
  IO.pure(Cr, CrFail{95, "bendbis-check runs no TCP.connect (bendbis does)"})

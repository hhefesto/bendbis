import Base
import ./Load.bend as Ld
import ./Valid.bend as V

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# CompOff: Comp.bend's entry (emit.io, `bend FILE -o OUT`) with no C
# emission, for bendbis-check (flake.nix: Gate2.bend imports this file in
# Comp.bend's place). The emitter and the modules only it reads (Cb, Ca,
# Em1..Em5, Pure, RuntimeC) are then not in the program, and comp.ts's type
# facts count fewer of the checker's types as shared. `-o` answers that
# bendbis-check has no C lane; a check emits nothing, so a check's answer
# is Comp.bend's build's.

def emit.io(+ld: Ld.Ld, +base: String, +bc: V.Bc, +out: String) -> IO(V.Rn):
  IO.pure(V.Rn, V.RnOut{V.out.fail("bendbis-check emits no C (bendbis does)")})

import Base
import ./F64.bend as F
import ./SPEC.bend as S

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# NATIVE32: what Base's F32 natives are, stated: op(a, b) is SPEC.bend's
# s32 op on their bits (the same bits, or both NaN: S.s32.same). Base
# declares them as laws with a type and nothing else, so no checker can
# compute them and these cannot be proven in Bend: they are axioms about
# upstream's executors (`bend lib/NATIVE32.bend` prints SOME PROOFS FAIL,
# 8 TODOs, as long as Base's are natives). tests/f32.zsh holds them on
# inputs, on the C and the JS that upstream builds.

law add:
  for a: F32
  for b: F32
  {S.s32.same(F.f32.bits(F32.add(a, b)), S.s32.add(F.f32.bits(a), F.f32.bits(b))) == True{} : Bool}

law sub:
  for a: F32
  for b: F32
  {S.s32.same(F.f32.bits(F32.sub(a, b)), S.s32.sub(F.f32.bits(a), F.f32.bits(b))) == True{} : Bool}

law mul:
  for a: F32
  for b: F32
  {S.s32.same(F.f32.bits(F32.mul(a, b)), S.s32.mul(F.f32.bits(a), F.f32.bits(b))) == True{} : Bool}

law div:
  for a: F32
  for b: F32
  {S.s32.same(F.f32.bits(F32.div(a, b)), S.s32.div(F.f32.bits(a), F.f32.bits(b))) == True{} : Bool}

law sqrt:
  for a: F32
  {S.s32.same(F.f32.bits(F32.sqrt(a)), S.s32.sqrt(F.f32.bits(a))) == True{} : Bool}

law neg:
  for a: F32
  {S.s32.same(F.f32.bits(F32.neg(a)), S.s32.neg(F.f32.bits(a))) == True{} : Bool}

law is_lt:
  for a: F32
  for b: F32
  {F32.is_lt(a, b) == S.s32.lt(F.f32.bits(a), F.f32.bits(b)) : Bool}

law is_eq:
  for a: F32
  for b: F32
  {F32.is_eq(a, b) == S.s32.eq(F.f32.bits(a), F.f32.bits(b)) : Bool}

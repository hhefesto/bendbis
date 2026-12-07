import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Check.bend as C
import ../Kernel.bend as Kn
import ./Logic.bend as G

# LAW (affine): the checker runs Spec's affine on every def's body.

def NoDef(m: Maybe<&2, S.Def>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{d}:
      Empty

def body(m: Maybe<&2, S.Def>) -> S.Tm:
  match m:
    case None{}:
      S.Rfl{}
    case Some{S.Def{T, v}}:
      v

def aff.at(bk: S.Book, k: Nat, -T: S.Tm, -v: S.Tm, e: {B.aff(bk) == True{} : Bool}, at: {List.get(&2, S.Def, bk, k) == Some{S.Def{T, v}} : Maybe<&2, S.Def>}) -> {S.affine(v) == True{} : Bool}:
  match bk k:
    case Nil{} j:
      Empty.absurd({S.affine(v) == True{} : Bool}, (%at : NoDef(_); Unit{}))
    case Con{S.Def{T2, v2}, r} 0n:
      %Equal.cong(Maybe<&2, S.Def>, S.Tm, body, Some{S.Def{T2, v2}}, Some{S.Def{T, v}}, at) : {S.affine(_) == True{} : Bool}
      G.and.l(S.affine(v2), B.aff(r), e)
    case Con{S.Def{T2, v2}, r} 1n+p:
      aff.at(r, p, T, v, G.and.r(S.affine(v2), B.aff(r), e), at)

def affine(+bk: S.Book, ok: {B.check(bk) == True{} : Bool}, k: Nat, -T: S.Tm, -v: S.Tm, at: {List.get(&2, S.Def, bk, k) == Some{S.Def{T, v}} : Maybe<&2, S.Def>}) -> {S.affine(v) == True{} : Bool}:
  aff.at(bk, k, T, v, G.and.l(B.aff(bk), Bool.and(C.typed(bk), Kn.book(bk)), ok), at)

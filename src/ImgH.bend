import Base
import ./Core.bend as C
import ./High.bend as H
import ./Wnf.bend as W
import ./Img.bend as I

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# ImgH: Base checked once a build, not once a process (DESIGN.md, "ana-fit",
# the check lane). A check of Base (Valid.bend's base.check, with no
# elaboration kept: --check-only and runs) is a function of Base's text
# alone, as its read is (Img.bend). `bendbis basechk FILE..` prints, for
# each base.bend given, what that check leaves (the book's entries as
# term_higher made them, the constructors, the book after the check, the
# templates' instances) as a Bend constant (src/BaseChk.bend, made by
# gate/basechk.sh), and Valid's base.check.img answers a Base whose text has
# an image's fingerprint with the image, its file records made from the
# files as base.check makes them. The gate, `bendbis basechk-check FILE`,
# checks FILE as Base both ways and compares the two answers, printed in
# full, byte for byte.

# a check's image: the fingerprint of Base's text (UTF-16 units, Img's
# fp), and the check's th, ct, fin and tp (Valid's Bc)
type BChk is Data:
  BChk{len: U32, h1: U32, h2: U32, th: Map<&2, W.Td>, ct: Map<&2, W.Cr>, fin: Map<&2, W.Td>, tp: Map<&2, Map<&2, String>>}

def chk.is(+f: I.Fp, +c: BChk) -> Bool:
  match f c:
    case I.Fp{+a, +b, +d} BChk{+x, +y, +z, th, ct, fin, tp}:
      Bool.and(U32.is_eq(a, x), Bool.and(U32.is_eq(b, y), U32.is_eq(d, z)))

# the image whose fingerprint f is, if any (the list is short)
def find(+f: I.Fp, xs: List<&2, BChk>) -> Maybe<&2, BChk>:
  match xs:
    case Nil{}:
      None{}
    case Con{+c, t}:
      Bool.pick(Maybe<&2, BChk>, chk.is(f, c), Some{c}, find(f, t))

# HTerms, as Bend
# ---------------
#
# One machine over jobs (H, Cl, Em, Ev and HB name each other); a job
# writes its value before what the jobs after it write. LTerms and
# patterns are Img's.

type Hj is Data:
  HjH{h: H.H}
  HjHs{hs: List<&2, H.H>, first: Bool}
  HjCl{c: H.Cl}
  HjEm{e: H.Em}
  HjEv{v: H.Ev}
  HjHBs{bs: List<&2, H.HB>, first: Bool}
  HjTxt{s: String}

def p.pat(p: C.Pat, acc: String) -> String:
  I.pj.go(4294967295n, [I.PjPat{p}], acc)

def p.bms(ms: List<&2, H.Bm>, first: Bool, acc: String) -> String:
  match ms:
    case Nil{}:
      "]" ++ acc
    case Con{H.Bm{k, +i, q}, t}:
      Bool.pick(String, first, "", ", ") ++ "H.Bm{" ++ I.p.str(k, ", " ++ I.p.u32(i, ", " ++ I.p.q(q, "}" ++ p.bms(t, False{}, acc))))

def txt(s: String) -> Hj:
  HjTxt{s}

def ph.go(+fuel: Nat, js: List<&2, Hj>, acc: String) -> String:
  match fuel js:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+f Con{HjTxt{s}, r}:
      s ++ ph.go(f, r, acc)
    case 1n+f Con{HjHs{Nil{}, first}, r}:
      "]" ++ ph.go(f, r, acc)
    case 1n+f Con{HjHs{Con{h, hs}, True{}}, r}:
      ph.go(f, HjH{h} <> HjHs{hs, False{}} <> r, acc)
    case 1n+f Con{HjHs{Con{h, hs}, False{}}, r}:
      ", " ++ ph.go(f, HjH{h} <> HjHs{hs, False{}} <> r, acc)
    case 1n+f Con{HjHBs{Nil{}, first}, r}:
      "]" ++ ph.go(f, r, acc)
    case 1n+f Con{HjHBs{Con{H.HB{k, +i, q, v}, bs}, first}, r}:
      Bool.pick(String, first, "", ", ") ++ "H.HB{" ++ I.p.str(k, ", " ++ I.p.u32(i, ", " ++ I.p.q(q, ", " ++ ph.go(f, HjH{v} <> txt("}") <> HjHBs{bs, False{}} <> r, acc))))
    case 1n+f Con{HjEm{e}, r}:
      match e:
        case H.EmTip{}:
          "H.EmTip{}" ++ ph.go(f, r, acc)
        case H.EmBin{v, l, rr}:
          "H.EmBin{" ++ ph.go(f, HjEv{v} <> txt(", ") <> HjEm{l} <> txt(", ") <> HjEm{rr} <> txt("}") <> r, acc)
    case 1n+f Con{HjEv{v}, r}:
      match v:
        case H.EvNo{}:
          "H.EvNo{}" ++ ph.go(f, r, acc)
        case H.EvH{h}:
          "H.EvH{" ++ ph.go(f, HjH{h} <> txt("}") <> r, acc)
        case H.EvP{q, m}:
          "H.EvP{" ++ p.pat(q, ", " ++ ph.go(f, HjEm{m} <> txt("}") <> r, acc))
    case 1n+f Con{HjCl{c}, r}:
      match c:
        case H.ClH{ev, +i, b}:
          "H.ClH{" ++ ph.go(f, HjEm{ev} <> txt(", " ++ I.p.u32(i, ", " ++ I.p.tm(b, "}"))) <> r, acc)
        case H.ClL{ev, ms, b}:
          "H.ClL{" ++ ph.go(f, HjEm{ev} <> txt(", [" ++ p.bms(ms, True{}, ", " ++ I.p.tm(b, "}"))) <> r, acc)
        case H.ClExt{t, k, +n, xs}:
          "H.ClExt{" ++ ph.go(f, HjH{t} <> txt(", " ++ I.p.str(k, ", " ++ I.p.u32(n, ", ["))) <> HjHs{xs, True{}} <> txt("}") <> r, acc)
        case H.ClRwt{a, T, s}:
          "H.ClRwt{" ++ ph.go(f, HjH{a} <> txt(", ") <> HjH{T} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc)
        case H.ClK{t}:
          "H.ClK{" ++ ph.go(f, HjH{t} <> txt("}") <> r, acc)
        case H.ClMat{tq, tb, cb, +n, xs, k, s}:
          "H.ClMat{" ++ I.p.q(tq, ", " ++ ph.go(f, HjCl{tb} <> txt(", ") <> HjCl{cb} <> txt(", " ++ I.p.u32(n, ", [")) <> HjHs{xs, True{}} <> txt(", " ++ I.p.str(k, ", " ++ I.p.sp(s, "}"))) <> r, acc))
        case H.ClO{ps, b}:
          "H.ClO{[" ++ I.p.u32s(ps, True{}, ", " ++ ph.go(f, HjH{b} <> txt("}") <> r, acc))
        case H.ClEta{t, B, +n}:
          "H.ClEta{" ++ ph.go(f, HjH{t} <> txt(", ") <> HjCl{B} <> txt(", " ++ I.p.u32(n, "}")) <> r, acc)
    case 1n+f Con{HjH{h}, r}:
      match h:
        case H.HVar{k, +i, s}:
          "H.HVar{" ++ I.p.str(k, ", " ++ I.p.u32(i, ", " ++ I.p.sp(s, "}" ++ ph.go(f, r, acc))))
        case H.HVal{k, +i, s, v}:
          "H.HVal{" ++ I.p.str(k, ", " ++ I.p.u32(i, ", " ++ I.p.sp(s, ", " ++ ph.go(f, HjH{v} <> txt("}") <> r, acc))))
        case H.HRef{k, s, b}:
          "H.HRef{" ++ I.p.str(k, ", " ++ I.p.sp(s, ", " ++ I.p.bool(b, "}" ++ ph.go(f, r, acc))))
        case H.HLet{bs, cl, s}:
          "H.HLet{[" ++ ph.go(f, HjHBs{bs, True{}} <> txt(", ") <> HjCl{cl} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc)
        case H.HTyp{g, s}:
          "H.HTyp{" ++ ph.go(f, HjH{g} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc)
        case H.HQnt{s}:
          "H.HQnt{" ++ I.p.sp(s, "}" ++ ph.go(f, r, acc))
        case H.HQua{q, s}:
          "H.HQua{" ++ I.p.q(q, ", " ++ I.p.sp(s, "}" ++ ph.go(f, r, acc)))
        case H.HMin{a, b, s}:
          "H.HMin{" ++ ph.go(f, HjH{a} <> txt(", ") <> HjH{b} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc)
        case H.HAll{q, k, +i, A, cl, s}:
          "H.HAll{" ++ I.p.q(q, ", " ++ I.p.str(k, ", " ++ I.p.u32(i, ", " ++ ph.go(f, HjH{A} <> txt(", ") <> HjCl{cl} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc))))
        case H.HLam{k, +i, cl, s, q}:
          "H.HLam{" ++ I.p.str(k, ", " ++ I.p.u32(i, ", " ++ ph.go(f, HjCl{cl} <> txt(", " ++ I.p.sp(s, ", " ++ I.p.q(q, "}"))) <> r, acc)))
        case H.HApp{g, x, s}:
          "H.HApp{" ++ ph.go(f, HjH{g} <> txt(", ") <> HjH{x} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc)
        case H.HAdt{k, xs, rs, s}:
          "H.HAdt{" ++ I.p.str(k, ", [" ++ ph.go(f, HjHs{xs, True{}} <> txt(", [" ++ I.p.strs(rs, True{}, ", " ++ I.p.sp(s, "}"))) <> r, acc))
        case H.HCtr{k, xs, s}:
          "H.HCtr{" ++ I.p.str(k, ", [" ++ ph.go(f, HjHs{xs, True{}} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc))
        case H.HNat{+v, s}:
          "H.HNat{" ++ I.p.u32(v, ", " ++ I.p.sp(s, "}" ++ ph.go(f, r, acc)))
        case H.HBig{+v, s}:
          "H.HBig{" ++ I.p.nat(v, ", " ++ I.p.sp(s, "}" ++ ph.go(f, r, acc)))
        case H.HU32{+v, s}:
          "H.HU32{" ++ I.p.u32(v, ", " ++ I.p.sp(s, "}" ++ ph.go(f, r, acc)))
        case H.HF32{+v, s}:
          "H.HF32{" ++ I.p.u32(v, ", " ++ I.p.sp(s, "}" ++ ph.go(f, r, acc)))
        case H.HStr{v, s}:
          "H.HStr{[" ++ I.p.u32s(v, True{}, ", " ++ I.p.sp(s, "}" ++ ph.go(f, r, acc)))
        case H.HMat{k, g, m, s}:
          "H.HMat{" ++ I.p.str(k, ", " ++ ph.go(f, HjH{g} <> txt(", ") <> HjH{m} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc))
        case H.HEfq{s}:
          "H.HEfq{" ++ I.p.sp(s, "}" ++ ph.go(f, r, acc))
        case H.HEql{a, b, T, s}:
          "H.HEql{" ++ ph.go(f, HjH{a} <> txt(", ") <> HjH{b} <> txt(", ") <> HjH{T} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc)
        case H.HRfl{s}:
          "H.HRfl{" ++ I.p.sp(s, "}" ++ ph.go(f, r, acc))
        case H.HRwt{e, q, g, s}:
          "H.HRwt{" ++ ph.go(f, HjH{e} <> txt(", ") <> HjH{q} <> txt(", ") <> HjH{g} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc)
        case H.HHol{k, s}:
          "H.HHol{" ++ I.p.str(k, ", " ++ I.p.sp(s, "}" ++ ph.go(f, r, acc)))
        case H.HAnn{x, T, s}:
          "H.HAnn{" ++ ph.go(f, HjH{x} <> txt(", ") <> HjH{T} <> txt(", " ++ I.p.sp(s, "}")) <> r, acc)

def p.h(h: H.H, acc: String) -> String:
  ph.go(4294967295n, [HjH{h}], acc)

# The book
# --------

def p.mh(m: Maybe<&2, H.H>, acc: String) -> String:
  match m:
    case None{}:
      "None{}" ++ acc
    case Some{h}:
      "Some{" ++ p.h(h, "}" ++ acc)

def p.cars(cs: List<&2, W.Car>, first: Bool, acc: String) -> String:
  match cs:
    case Nil{}:
      "]" ++ acc
    case Con{W.Car{+i, h}, t}:
      Bool.pick(String, first, "", ", ") ++ "W.Car{" ++ I.p.u32(i, ", " ++ p.h(h, "}" ++ p.cars(t, False{}, acc)))

def p.mbool(m: Map<&2, Bool>, acc: String) -> String:
  match m:
    case MTip{}:
      "MTip{}" ++ acc
    case MLeaf{k, v}:
      "MLeaf{" ++ I.p.str(k, ", " ++ I.p.bool(v, "}" ++ acc))
    case MNode{+pos, lo, hi}:
      "MNode{" ++ I.p.nat(pos, ", " ++ p.mbool(lo, ", " ++ p.mbool(hi, "}" ++ acc)))

def p.mdn(m: Maybe<&2, W.Dn>, acc: String) -> String:
  match m:
    case None{}:
      "None{}" ++ acc
    case Some{W.Dn{rs, e, cs}}:
      "Some{W.Dn{" ++ p.mbool(rs, ", " ++ I.p.tm(e, ", [" ++ p.cars(cs, True{}, "}}" ++ acc)))

def p.cr(c: W.Cr, acc: String) -> String:
  match c:
    case W.Cr{k, +n, T, f}:
      "W.Cr{" ++ I.p.str(k, ", " ++ I.p.u32(n, ", " ++ p.h(T, ", " ++ I.p.str(f, "}" ++ acc))))

def p.crs(cs: List<&2, W.Cr>, first: Bool, acc: String) -> String:
  match cs:
    case Nil{}:
      "]" ++ acc
    case Con{c, t}:
      Bool.pick(String, first, "", ", ") ++ p.cr(c, p.crs(t, False{}, acc))

def p.td(t: W.Td, acc: String) -> String:
  match t:
    case W.TdNo{}:
      "W.TdNo{}" ++ acc
    case W.TdAdt{+n, +g, T, c, b}:
      "W.TdAdt{" ++ I.p.u32(n, ", " ++ I.p.u32(g, ", " ++ p.h(T, ", [" ++ p.crs(c, True{}, ", " ++ I.p.bool(b, "}" ++ acc)))))
    case W.TdDef{+n, +x, T, v, b, u, ffi, l, rs}:
      "W.TdDef{" ++ I.p.u32(n, ", " ++ I.p.u32(x, ", " ++ p.h(T, ", " ++ p.mh(v, ", " ++ I.p.bool(b, ", " ++ I.p.bool(u, ", " ++ I.p.bool(ffi, ", " ++ I.p.bool(l, ", " ++ p.mdn(rs, "}" ++ acc)))))))))

def p.mtd(m: Map<&2, W.Td>, acc: String) -> String:
  match m:
    case MTip{}:
      "MTip{}" ++ acc
    case MLeaf{k, v}:
      "MLeaf{" ++ I.p.str(k, ",\n      " ++ p.td(v, "}" ++ acc))
    case MNode{+pos, lo, hi}:
      "MNode{" ++ I.p.nat(pos, ",\n    " ++ p.mtd(lo, ",\n    " ++ p.mtd(hi, "}" ++ acc)))

def p.mcr(m: Map<&2, W.Cr>, acc: String) -> String:
  match m:
    case MTip{}:
      "MTip{}" ++ acc
    case MLeaf{k, v}:
      "MLeaf{" ++ I.p.str(k, ", " ++ p.cr(v, "}" ++ acc))
    case MNode{+pos, lo, hi}:
      "MNode{" ++ I.p.nat(pos, ",\n    " ++ p.mcr(lo, ",\n    " ++ p.mcr(hi, "}" ++ acc)))

def p.mstr(m: Map<&2, String>, acc: String) -> String:
  match m:
    case MTip{}:
      "MTip{}" ++ acc
    case MLeaf{k, v}:
      "MLeaf{" ++ I.p.str(k, ", " ++ I.p.str(v, "}" ++ acc))
    case MNode{+pos, lo, hi}:
      "MNode{" ++ I.p.nat(pos, ", " ++ p.mstr(lo, ", " ++ p.mstr(hi, "}" ++ acc)))

def p.mms(m: Map<&2, Map<&2, String>>, acc: String) -> String:
  match m:
    case MTip{}:
      "MTip{}" ++ acc
    case MLeaf{k, v}:
      "MLeaf{" ++ I.p.str(k, ", " ++ p.mstr(v, "}" ++ acc))
    case MNode{+pos, lo, hi}:
      "MNode{" ++ I.p.nat(pos, ", " ++ p.mms(lo, ", " ++ p.mms(hi, "}" ++ acc)))

# an image, as BaseChk.bend's list holds it
def p.chk(c: BChk, acc: String) -> String:
  match c:
    case BChk{+n, +h1, +h2, th, ct, fin, tp}:
      "J.BChk{" ++ I.p.u32(n, ", " ++ I.p.u32(h1, ", " ++ I.p.u32(h2, ",\n    " ++ p.mtd(th, ",\n    " ++ p.mcr(ct, ",\n    " ++ p.mtd(fin, ",\n    " ++ p.mms(tp, "}" ++ acc)))))))

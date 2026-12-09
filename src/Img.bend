import Base
import ./Core.bend as C
import ./Lex.bend as L

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Img: Base read once a build, not once a process (DESIGN.md, "ana-fit",
# the check lane). Reading base.bend (79 KB, 508 declarations) is most of
# what a small file costs bendbis; its result is a function of the file's
# bytes alone. So `bendbis baseimg FILE..` prints, for each base.bend
# given, that result as a Bend constant (src/BaseImg.bend, made by
# gate/baseimg.sh), which the build compiles into the binary's static image;
# Load's base.load, given a base.bend whose bytes have an image's
# fingerprint (length and two 32-bit hashes), answers the image instead of
# reading it. Its meaning is the read it stands for: base.load(path) on
# those bytes. The gate (`bendbis baseimg-check FILE`) reads FILE both ways
# and compares the two answers printed in full, byte for byte; then the
# check gates run as before.

# a read's image: what Load's ld.go leaves for base.bend, but for the path,
# the library directory and the text, which a read takes from outside
type BImg is Data:
  BImg{len: U32, h1: U32, h2: U32, bk: L.Bk, ns: String, al: List<&2, L.Al>, ds: List<&2, C.Dcl>}

# Fingerprint
# -----------

type Fp is Data:
  Fp{len: U32, h1: U32, h2: U32}

# FNV-1a and a multiply-add hash over the bytes, and their count
def fp.go(xs: List<&2, U32>, +n: U32, +h1: U32, +h2: U32) -> Fp:
  match xs:
    case Nil{}:
      Fp{n, h1, h2}
    case Con{+b, t}:
      fp.go(t, (n + 1 : U32), ((h1 .^. b) * 16777619 : U32), ((h2 * 31 : U32) + b : U32))

def fp(xs: List<&2, U32>) -> Fp:
  fp.go(xs, 0, 2166136261, 7)

def fp.is(+f: Fp, +i: BImg) -> Bool:
  match f i:
    case Fp{+a, +b, +c} BImg{+x, +y, +z, bk, ns, al, ds}:
      Bool.and(U32.is_eq(a, x), Bool.and(U32.is_eq(b, y), U32.is_eq(c, z)))

# the image whose fingerprint the bytes have, if any (the list is short:
# Bool.pick's walk of the rest costs nothing)
def find(+f: Fp, xs: List<&2, BImg>) -> Maybe<&2, BImg>:
  match xs:
    case Nil{}:
      None{}
    case Con{+i, t}:
      Bool.pick(Maybe<&2, BImg>, fp.is(f, i), Some{i}, find(f, t))

# Printing a value as Bend
# ------------------------
#
# Each printer writes its value before acc (so the text is built once, in
# order); constructors are written with the aliases BaseImg.bend imports.

def hex.go(k: Nat, +n: U32, acc: String) -> String:
  match k:
    case 0n:
      acc
    case 1n+p:
      +d = (n .&. 15 : U32)
      hex.go(p, (n >> 4n : U32), SCon{Chr{(d + 48 + Bool.to_u32((d > 9 : U32)) * 39 : U32)}, acc})

def hex(+n: U32) -> String:
  hex.go(8n, n, SNil{})

def esc(+c: U32) -> String:
  Bool.pick(String, U32.is_eq(c, 34), "\\\"", Bool.pick(String, U32.is_eq(c, 92), "\\\\",
    Bool.pick(String, Bool.or(U32.is_lt(c, 32), U32.is_gt(c, 126)), "\\u{" ++ hex(c) ++ "}", SCon{Chr{c}, SNil{}})))

def p.chars(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      "\"" ++ acc
    case SCon{Chr{+c}, t}:
      esc(c) ++ p.chars(t, acc)

def p.str(s: String, acc: String) -> String:
  "\"" ++ p.chars(s, acc)

def p.u32(+n: U32, acc: String) -> String:
  U32.show(n) ++ acc

def p.nat(+n: Nat, acc: String) -> String:
  Nat.show(n) ++ "n" ++ acc

def p.bool(b: Bool, acc: String) -> String:
  match b:
    case True{}:
      "True{}" ++ acc
    case False{}:
      "False{}" ++ acc

def p.u32s(xs: List<&2, U32>, first: Bool, acc: String) -> String:
  match xs first:
    case Nil{} _:
      "]" ++ acc
    case Con{+x, t} True{}:
      p.u32(x, p.u32s(t, False{}, acc))
    case Con{+x, t} False{}:
      ", " ++ p.u32(x, p.u32s(t, False{}, acc))

def p.strs(xs: List<&2, String>, first: Bool, acc: String) -> String:
  match xs first:
    case Nil{} _:
      "]" ++ acc
    case Con{x, t} True{}:
      p.str(x, p.strs(t, False{}, acc))
    case Con{x, t} False{}:
      ", " ++ p.str(x, p.strs(t, False{}, acc))

def p.q(q: C.Q, acc: String) -> String:
  match q:
    case C.QN{}:
      "C.QN{}" ++ acc
    case C.QL{}:
      "C.QL{}" ++ acc
    case C.QM{}:
      "C.QM{}" ++ acc

def p.sp(s: C.Sp, acc: String) -> String:
  match s:
    case C.NoSp{}:
      "C.NoSp{}" ++ acc
    case C.Sp{+f, +b, +e}:
      "C.Sp{" ++ p.u32(f, ", " ++ p.u32(b, ", " ++ p.u32(e, "}" ++ acc)))

# patterns, terms and bindings: one machine over jobs (Bend has no mutual
# recursion); a job writes its value before what the jobs after it wrote
type Pj is Data:
  PjTm{t: C.Tm}
  PjTms{ts: List<&2, C.Tm>, first: Bool}
  PjPat{p: C.Pat}
  PjPats{ps: List<&2, C.Pat>, first: Bool}
  PjBnds{bs: List<&2, C.Bnd>, first: Bool}
  PjTxt{s: String}

def pj.str(s: String) -> Pj:
  PjTxt{s}

def pj.go(+fuel: Nat, js: List<&2, Pj>, acc: String) -> String:
  match fuel js:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+f Con{PjTxt{s}, r}:
      s ++ pj.go(f, r, acc)
    case 1n+f Con{PjTms{Nil{}, first}, r}:
      "]" ++ pj.go(f, r, acc)
    case 1n+f Con{PjTms{Con{t, ts}, True{}}, r}:
      pj.go(f, PjTm{t} <> PjTms{ts, False{}} <> r, acc)
    case 1n+f Con{PjTms{Con{t, ts}, False{}}, r}:
      ", " ++ pj.go(f, PjTm{t} <> PjTms{ts, False{}} <> r, acc)
    case 1n+f Con{PjPats{Nil{}, first}, r}:
      "]" ++ pj.go(f, r, acc)
    case 1n+f Con{PjPats{Con{pt, ps}, True{}}, r}:
      pj.go(f, PjPat{pt} <> PjPats{ps, False{}} <> r, acc)
    case 1n+f Con{PjPats{Con{pt, ps}, False{}}, r}:
      ", " ++ pj.go(f, PjPat{pt} <> PjPats{ps, False{}} <> r, acc)
    case 1n+f Con{PjBnds{Nil{}, first}, r}:
      "]" ++ pj.go(f, r, acc)
    case 1n+f Con{PjBnds{Con{C.Bnd{k, +i, q, v}, bs}, first}, r}:
      Bool.pick(String, first, "", ", ") ++ "C.Bnd{" ++ p.str(k, ", " ++ p.u32(i, ", " ++ p.q(q, ", " ++ pj.go(f, PjTm{v} <> pj.str("}") <> PjBnds{bs, False{}} <> r, acc))))
    case 1n+f Con{PjPat{pt}, r}:
      match pt:
        case C.PVar{k, +i, q, s}:
          "C.PVar{" ++ p.str(k, ", " ++ p.u32(i, ", " ++ p.q(q, ", " ++ p.sp(s, "}" ++ pj.go(f, r, acc)))))
        case C.PCtr{k, xs, s}:
          "C.PCtr{" ++ p.str(k, ", [" ++ pj.go(f, PjPats{xs, True{}} <> pj.str(", ") <> PjTxt{p.sp(s, "}")} <> r, acc))
    case 1n+f Con{PjTm{t}, r}:
      match t:
        case C.TVar{k, +i, s}:
          "C.TVar{" ++ p.str(k, ", " ++ p.u32(i, ", " ++ p.sp(s, "}" ++ pj.go(f, r, acc))))
        case C.TVr{k, +i, s, q}:
          "C.TVr{" ++ p.str(k, ", " ++ p.u32(i, ", " ++ p.sp(s, ", " ++ p.str(q, "}" ++ pj.go(f, r, acc)))))
        case C.TRef{k, s, b}:
          "C.TRef{" ++ p.str(k, ", " ++ p.sp(s, ", " ++ p.bool(b, "}" ++ pj.go(f, r, acc))))
        case C.TSub{+i, v, g, s}:
          "C.TSub{" ++ p.u32(i, ", " ++ pj.go(f, PjPat{v} <> pj.str(", ") <> PjTm{g} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc))
        case C.TLet{bs, g, s}:
          "C.TLet{[" ++ pj.go(f, PjBnds{bs, True{}} <> pj.str(", ") <> PjTm{g} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc)
        case C.TTyp{g, s}:
          "C.TTyp{" ++ pj.go(f, PjTm{g} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc)
        case C.TQnt{s}:
          "C.TQnt{" ++ p.sp(s, "}" ++ pj.go(f, r, acc))
        case C.TQua{q, s}:
          "C.TQua{" ++ p.q(q, ", " ++ p.sp(s, "}" ++ pj.go(f, r, acc)))
        case C.TMin{a, b, s}:
          "C.TMin{" ++ pj.go(f, PjTm{a} <> pj.str(", ") <> PjTm{b} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc)
        case C.TAll{q, k, +i, A, B, s}:
          "C.TAll{" ++ p.q(q, ", " ++ p.str(k, ", " ++ p.u32(i, ", " ++ pj.go(f, PjTm{A} <> pj.str(", ") <> PjTm{B} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc))))
        case C.TLam{k, +i, g, s, q}:
          "C.TLam{" ++ p.str(k, ", " ++ p.u32(i, ", " ++ pj.go(f, PjTm{g} <> PjTxt{", " ++ p.sp(s, ", " ++ p.q(q, "}"))} <> r, acc)))
        case C.TApp{g, x, s}:
          "C.TApp{" ++ pj.go(f, PjTm{g} <> pj.str(", ") <> PjTm{x} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc)
        case C.TAdt{k, xs, rs, s}:
          "C.TAdt{" ++ p.str(k, ", [" ++ pj.go(f, PjTms{xs, True{}} <> PjTxt{", [" ++ p.strs(rs, True{}, ", " ++ p.sp(s, "}"))} <> r, acc))
        case C.TCtr{k, xs, s}:
          "C.TCtr{" ++ p.str(k, ", [" ++ pj.go(f, PjTms{xs, True{}} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc))
        case C.TNat{+v, s}:
          "C.TNat{" ++ p.u32(v, ", " ++ p.sp(s, "}" ++ pj.go(f, r, acc)))
        case C.TU32{+v, s}:
          "C.TU32{" ++ p.u32(v, ", " ++ p.sp(s, "}" ++ pj.go(f, r, acc)))
        case C.TF32{+v, s}:
          "C.TF32{" ++ p.u32(v, ", " ++ p.sp(s, "}" ++ pj.go(f, r, acc)))
        case C.TStr{v, s}:
          "C.TStr{[" ++ p.u32s(v, True{}, ", " ++ p.sp(s, "}" ++ pj.go(f, r, acc)))
        case C.TMat{k, h, m, s}:
          "C.TMat{" ++ p.str(k, ", " ++ pj.go(f, PjTm{h} <> pj.str(", ") <> PjTm{m} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc))
        case C.TEfq{s}:
          "C.TEfq{" ++ p.sp(s, "}" ++ pj.go(f, r, acc))
        case C.TEql{a, b, T, s}:
          "C.TEql{" ++ pj.go(f, PjTm{a} <> pj.str(", ") <> PjTm{b} <> pj.str(", ") <> PjTm{T} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc)
        case C.TRfl{s}:
          "C.TRfl{" ++ p.sp(s, "}" ++ pj.go(f, r, acc))
        case C.TRwt{e, q, g, s}:
          "C.TRwt{" ++ pj.go(f, PjTm{e} <> pj.str(", ") <> PjTm{q} <> pj.str(", ") <> PjTm{g} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc)
        case C.THol{k, s}:
          "C.THol{" ++ p.str(k, ", " ++ p.sp(s, "}" ++ pj.go(f, r, acc)))
        case C.TAnn{x, T, s}:
          "C.TAnn{" ++ pj.go(f, PjTm{x} <> pj.str(", ") <> PjTm{T} <> PjTxt{", " ++ p.sp(s, "}")} <> r, acc)

def p.tm(t: C.Tm, acc: String) -> String:
  pj.go(4294967295n, [PjTm{t}], acc)

def p.cns(cs: List<&2, C.Cn>, first: Bool, acc: String) -> String:
  match cs:
    case Nil{}:
      "]" ++ acc
    case Con{C.Cn{k, +n, T}, t}:
      Bool.pick(String, first, "", ", ") ++ "C.Cn{" ++ p.str(k, ", " ++ p.u32(n, ", " ++ p.tm(T, "}" ++ p.cns(t, False{}, acc))))

def p.mtm(m: Maybe<&2, C.Tm>, acc: String) -> String:
  match m:
    case None{}:
      "None{}" ++ acc
    case Some{t}:
      "Some{" ++ p.tm(t, "}" ++ acc)

def p.dcl(d: C.Dcl, acc: String) -> String:
  match d:
    case C.DAdt{k, +n, +g, T, cs}:
      "C.DAdt{" ++ p.str(k, ", " ++ p.u32(n, ", " ++ p.u32(g, ", " ++ p.tm(T, ", [" ++ p.cns(cs, True{}, "}" ++ acc)))))
    case C.DDef{k, +n, +x, T, v, u, ffi, l, fl}:
      "C.DDef{" ++ p.str(k, ", " ++ p.u32(n, ", " ++ p.u32(x, ", " ++ p.tm(T, ", " ++ p.mtm(v, ", " ++ p.bool(u, ", [" ++ p.strs(ffi, True{}, ", " ++ p.bool(l, ", " ++ p.bool(fl, "}" ++ acc)))))))))

def p.dcls(ds: List<&2, C.Dcl>, first: Bool, acc: String) -> String:
  match ds:
    case Nil{}:
      "]" ++ acc
    case Con{d, t}:
      Bool.pick(String, first, "", ",\n    ") ++ p.dcl(d, p.dcls(t, False{}, acc))

def p.tld(t: C.Tld, acc: String) -> String:
  match t:
    case C.TlNone{}:
      "C.TlNone{}" ++ acc
    case C.TlAdt{+n, +g}:
      "C.TlAdt{" ++ p.u32(n, ", " ++ p.u32(g, "}" ++ acc))
    case C.TlDef{+n, +x, h, b, f}:
      "C.TlDef{" ++ p.u32(n, ", " ++ p.u32(x, ", " ++ p.bool(h, ", " ++ p.bool(b, ", " ++ p.bool(f, "}" ++ acc)))))

# Base's Map, constructor by constructor
def p.mtld(m: Map<&2, C.Tld>, acc: String) -> String:
  match m:
    case MTip{}:
      "MTip{}" ++ acc
    case MLeaf{k, v}:
      "MLeaf{" ++ p.str(k, ", " ++ p.tld(v, "}" ++ acc))
    case MNode{+pos, lo, hi}:
      "MNode{" ++ p.nat(pos, ", " ++ p.mtld(lo, ", " ++ p.mtld(hi, "}" ++ acc)))

def p.mu32(m: Map<&2, U32>, acc: String) -> String:
  match m:
    case MTip{}:
      "MTip{}" ++ acc
    case MLeaf{k, +v}:
      "MLeaf{" ++ p.str(k, ", " ++ p.u32(v, "}" ++ acc))
    case MNode{+pos, lo, hi}:
      "MNode{" ++ p.nat(pos, ", " ++ p.mu32(lo, ", " ++ p.mu32(hi, "}" ++ acc)))

def p.bk(b: L.Bk, acc: String) -> String:
  match b:
    case L.Bk{tl, ct, btl, bct, bon, +hols}:
      "L.Bk{" ++ p.mtld(tl, ", " ++ p.mu32(ct, ", " ++ p.mtld(btl, ", " ++ p.mu32(bct, ", " ++ p.bool(bon, ", " ++ p.u32(hols, "}" ++ acc))))))

def p.als(xs: List<&2, L.Al>, first: Bool, acc: String) -> String:
  match xs:
    case Nil{}:
      "]" ++ acc
    case Con{L.Al{a, ns}, t}:
      Bool.pick(String, first, "", ", ") ++ "L.Al{" ++ p.str(a, ", " ++ p.str(ns, "}" ++ p.als(t, False{}, acc)))

# an image, as BaseImg.bend's list holds it
def p.img(i: BImg, acc: String) -> String:
  match i:
    case BImg{+n, +h1, +h2, bk, ns, al, ds}:
      "I.BImg{" ++ p.u32(n, ", " ++ p.u32(h1, ", " ++ p.u32(h2, ",\n    " ++ p.bk(bk, ",\n    " ++ p.str(ns, ", [" ++ p.als(al, True{}, ",\n    [" ++ p.dcls(ds, True{}, "}" ++ acc)))))))

import Base
import ./Text.bend as T
import ./Core.bend as C

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# High: bend.ts's term_higher and term_lower. An HTerm's binder holds a
# closure: bend.ts's JS function is here an environment and the LTerm body
# it reads, so a Lam, an All's codomain and a Let's body wait as they do
# there, and are read where term_lower (or a beta step) opens them. The
# order of the work, and so which unannotated operator is reported first,
# is bend.ts's: term_higher reads every part outside a binder at once,
# term_lower opens the binders left to right.

type H is Data:
  HVar{k: String, i: U32, s: C.Sp}
  HVal{k: String, i: U32, s: C.Sp, v: H}
  HRef{k: String, s: C.Sp, b: Bool}
  HLet{bs: List<&2, HB>, cl: Cl, s: C.Sp}
  HTyp{g: H, s: C.Sp}
  HQnt{s: C.Sp}
  HQua{q: C.Q, s: C.Sp}
  HMin{a: H, b: H, s: C.Sp}
  HAll{q: C.Q, k: String, i: U32, A: H, cl: Cl, s: C.Sp}
  HLam{k: String, i: U32, cl: Cl, s: C.Sp, q: C.Q}
  HApp{f: H, x: H, s: C.Sp}
  HAdt{k: String, x: List<&2, H>, r: List<&2, String>, s: C.Sp}
  HCtr{k: String, x: List<&2, H>, s: C.Sp}
  HNat{v: U32, s: C.Sp}
  HBig{v: Nat, s: C.Sp}
  HU32{v: U32, s: C.Sp}
  HF32{v: U32, s: C.Sp}
  HStr{v: List<&2, U32>, s: C.Sp}
  HMat{k: String, h: H, m: H, s: C.Sp}
  HEfq{s: C.Sp}
  HEql{a: H, b: H, T: H, s: C.Sp}
  HRfl{s: C.Sp}
  HRwt{e: H, p: H, f: H, s: C.Sp}
  HHol{k: String, s: C.Sp}
  HAnn{x: H, T: H, s: C.Sp}

type HB is Data:
  HB{k: String, i: U32, q: C.Q, v: H}

# a binder's closure (bend.ts's JS functions, as data): term_higher's, a body
# read in its environment with index i (a Let's, one index a binding)
# bound to the argument; lhs_ext's, the stuck call t waiting for n more of
# the fields of k (xs, the ones so far, newest first); check-rwt's motive
# type; a constant; check-mat's goal for a case's fields (Check.bend)
type Cl is Data:
  ClH{ev: Em, i: U32, b: C.Tm}
  ClL{ev: Em, ms: List<&2, Bm>, b: C.Tm}
  ClExt{t: H, k: String, n: U32, xs: List<&2, H>}
  ClRwt{a: H, T: H, s: C.Sp}
  ClK{t: H}
  ClMat{tq: C.Q, tb: Cl, cb: Cl, n: U32, xs: List<&2, H>, k: String, s: C.Sp}
  ClO{ps: List<&2, U32>, b: H}
  ClEta{t: H, B: Cl, n: U32}

# ClO and ClEta are the compiler's (src/Em.bend): a binder it builds already
# open (comp.ts's let_open, arm_self's rebuilt binders), its probes' numbers
# and its body, applied by substituting; and term_eta's lambda, t waiting
# for n more arguments (B, the type's codomain): applied to y, t y once n
# is 1, else (Wnf's apc, which reads the book) another such lambda

# a Let binding's name, index and quantity
type Bm is Data:
  Bm{k: String, i: U32, q: C.Q}

# an environment entry: nothing, an HTerm, or a Sub's pattern, read in its
# own environment at the occurrence's span
type Ev is Data:
  EvNo{}
  EvH{h: H}
  EvP{p: C.Pat, ev: Em}

# an environment: binder index to entry, a trie as bend.ts's PMap (key 0
# here, an odd key k left as (k-1)/2, an even one right as (k-2)/2). bend.ts
# keeps a list and walks it; a flattened match's Subs make that list as
# long as its patterns are deep, and every node a Sub's pattern expands
# into walks it again (CorpusV2.bend's c2.args: 31 string patterns), so
# the walk is a trie lookup here: the key's binary digits, not the binders
type Em is Data:
  EmTip{}
  EmBin{v: Ev, l: Em, r: Em}

# what one step of the machine answers
type HR is Data:
  HRH{h: H}
  HRHs{hs: List<&2, H>}
  HRT{t: C.Tm}
  HRTs{ts: List<&2, C.Tm>}
  HRE{e: C.Er}

# Spans
# -----

def h.s(h: H) -> C.Sp:
  match h:
    case HVar{k, i, s}:
      s
    case HVal{k, i, s, v}:
      s
    case HRef{k, s, b}:
      s
    case HLet{bs, cl, s}:
      s
    case HTyp{g, s}:
      s
    case HQnt{s}:
      s
    case HQua{q, s}:
      s
    case HMin{a, b, s}:
      s
    case HAll{q, k, i, A, cl, s}:
      s
    case HLam{k, i, cl, s, q}:
      s
    case HApp{f, x, s}:
      s
    case HAdt{k, x, r, s}:
      s
    case HCtr{k, x, s}:
      s
    case HNat{v, s}:
      s
    case HBig{v, s}:
      s
    case HU32{v, s}:
      s
    case HF32{v, s}:
      s
    case HStr{v, s}:
      s
    case HMat{k, h, m, s}:
      s
    case HEfq{s}:
      s
    case HEql{a, b, T, s}:
      s
    case HRfl{s}:
      s
    case HRwt{e, p, f, s}:
      s
    case HHol{k, s}:
      s
    case HAnn{x, T, s}:
      s

def h.with_sp(h: H, s: C.Sp) -> H:
  match h:
    case HVar{k, i, u}:
      HVar{k, i, s}
    case HVal{k, i, u, v}:
      HVal{k, i, s, v}
    case HRef{k, u, b}:
      HRef{k, s, b}
    case HLet{bs, cl, u}:
      HLet{bs, cl, s}
    case HTyp{g, u}:
      HTyp{g, s}
    case HQnt{u}:
      HQnt{s}
    case HQua{q, u}:
      HQua{q, s}
    case HMin{a, b, u}:
      HMin{a, b, s}
    case HAll{q, k, i, A, cl, u}:
      HAll{q, k, i, A, cl, s}
    case HLam{k, i, cl, u, q}:
      HLam{k, i, cl, s, q}
    case HApp{f, x, u}:
      HApp{f, x, s}
    case HAdt{k, x, r, u}:
      HAdt{k, x, r, s}
    case HCtr{k, x, u}:
      HCtr{k, x, s}
    case HNat{v, u}:
      HNat{v, s}
    case HBig{v, u}:
      HBig{v, s}
    case HU32{v, u}:
      HU32{v, s}
    case HF32{v, u}:
      HF32{v, s}
    case HStr{v, u}:
      HStr{v, s}
    case HMat{k, h, m, u}:
      HMat{k, h, m, s}
    case HEfq{u}:
      HEfq{s}
    case HEql{a, b, T, u}:
      HEql{a, b, T, s}
    case HRfl{u}:
      HRfl{s}
    case HRwt{e, p, f, u}:
      HRwt{e, p, f, s}
    case HHol{k, u}:
      HHol{k, s}
    case HAnn{x, T, u}:
      HAnn{x, T, s}

# term_force and term_strip: through a Var's value, and through annotations
def h.force(h: H) -> H:
  match h:
    case HVal{k, i, s, v}:
      h.force(v)
    case h:
      h

def h.strip.go(h: H) -> H:
  match h:
    case HVal{k, i, s, v}:
      h.strip.go(v)
    case HAnn{x, A, s}:
      h.strip.go(x)
    case h:
      h

def h.strip(h: H) -> H:
  h.strip.go(h)

def h.is_cell(h: H) -> Bool:
  match h:
    case HVar{k, i, s}:
      U32.is_eq(i, C.MINUS())
    case HVal{k, +i, s, v}:
      U32.is_ge(i, 2147483648)
    case _:
      False{}

# a value found for a variable takes the occurrence's span when it has
# none of its own (and is no share cell)
def h.adopt.at(z: Bool, h: H, s: C.Sp) -> H:
  match z:
    case True{}:
      h
    case False{}:
      h.with_sp(h, s)

def h.adopt(+h: H, +s: C.Sp) -> H:
  h.adopt.at(Bool.or(Bool.or(C.sp.has(h.s(h)), Bool.not(C.sp.has(s))), h.is_cell(h)), h, s)

# Environments
# ------------

# where key k goes at a node: 0n here, 1n left, 2n right
def em.side(+k: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(k, 0), 0n, Bool.pick(Nat, U32.is_eq((k .&. 1 : U32), 1), 1n, 2n))

# the key below, for side 1n or 2n
def em.down(+k: U32, side: Nat) -> U32:
  match side:
    case 1n:
      (k >> 1n : U32)
    case _:
      ((k >> 1n : U32) - 1 : U32)

# a U32 key has at most 32 binary digits, so 33 steps always reach it
def em.fuel() -> Nat:
  33n

def em.get.go(fuel: Nat, m: Em, side: Nat, +k: U32) -> Ev:
  match fuel m:
    case 0n _:
      EvNo{}
    case _ EmTip{}:
      EvNo{}
    case 1n+f EmBin{v, l, r}:
      match side:
        case 0n:
          v
        case 1n:
          +j = em.down(k, 1n)
          em.get.go(f, l, em.side(j), j)
        case _:
          +j = em.down(k, 2n)
          em.get.go(f, r, em.side(j), j)

def em.get(m: Em, +k: U32) -> Ev:
  em.get.go(em.fuel(), m, em.side(k), k)

def em.set.go(fuel: Nat, m: Em, side: Nat, +k: U32, x: Ev) -> Em:
  match fuel m:
    case 0n m:
      m
    case 1n+f EmTip{}:
      match side:
        case 0n:
          EmBin{x, EmTip{}, EmTip{}}
        case 1n:
          +j = em.down(k, 1n)
          EmBin{EvNo{}, em.set.go(f, EmTip{}, em.side(j), j, x), EmTip{}}
        case _:
          +j = em.down(k, 2n)
          EmBin{EvNo{}, EmTip{}, em.set.go(f, EmTip{}, em.side(j), j, x)}
    case 1n+f EmBin{v, l, r}:
      match side:
        case 0n:
          EmBin{x, l, r}
        case 1n:
          +j = em.down(k, 1n)
          EmBin{v, em.set.go(f, l, em.side(j), j, x), r}
        case _:
          +j = em.down(k, 2n)
          EmBin{v, l, em.set.go(f, r, em.side(j), j, x)}

# m with index k bound to x (list_set: the nearer binding wins)
def em.set(m: Em, +k: U32, x: Ev) -> Em:
  em.set.go(em.fuel(), m, em.side(k), k, x)

# The indices a body reads its environment at: every TVar's, every
# pattern variable's (a TSub's pattern is read in the environment it is
# bound in), each once. A closure means λx. ⟦b⟧(ev[i ↦ x]), and the machine
# reads ev only at these, so a closure whose environment keeps only them
# means the same (the law sb.keep, below); substitution walks only those.
# whether i is in xs (z: whether the entry before was it)
def tv.hz(xs: List<&2, U32>, z: Bool, +i: U32) -> Bool:
  match xs z:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{+x, t} False{}:
      tv.hz(t, U32.is_eq(x, i), i)

def tv.has(xs: List<&2, U32>, +i: U32) -> Bool:
  tv.hz(xs, False{}, i)

def tv.add.at(z: Bool, +i: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match z:
    case True{}:
      acc
    case False{}:
      i <> acc

def tv.add(+i: U32, +acc: List<&2, U32>) -> List<&2, U32>:
  tv.add.at(tv.has(acc, i), i, acc)

def tv.bnds(bs: List<&2, C.Bnd>, acc: List<&2, C.Tm>) -> List<&2, C.Tm>:
  match bs:
    case Nil{}:
      acc
    case Con{C.Bnd{k, i, q, v}, r}:
      tv.bnds(r, v <> acc)

def tv.pats(ps: List<&2, C.Pat>, acc: List<&2, U32>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      acc
    case Con{C.PVar{k, +i, q, s}, r}:
      tv.pats(r, tv.add(i, acc))
    case Con{C.PCtr{k, xs, s}, r}:
      tv.pats(r, tv.pats(xs, acc))

def tv.go(+fuel: Nat, js: List<&2, C.Tm>, acc: List<&2, U32>) -> List<&2, U32>:
  match fuel js:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+f Con{t, r}:
      match t:
        case C.TVar{k, +i, s}:
          tv.go(f, r, tv.add(i, acc))
        case C.TSub{i, v, g, s}:
          tv.go(f, g <> r, tv.pats([v], acc))
        case C.TLet{bs, g, s}:
          tv.go(f, tv.bnds(bs, g <> r), acc)
        case C.TTyp{g, s}:
          tv.go(f, g <> r, acc)
        case C.TMin{a, b, s}:
          tv.go(f, a <> b <> r, acc)
        case C.TAll{q, k, i, A, B, s}:
          tv.go(f, A <> B <> r, acc)
        case C.TLam{k, i, g, s, q}:
          tv.go(f, g <> r, acc)
        case C.TApp{g, x, s}:
          tv.go(f, g <> x <> r, acc)
        case C.TAdt{k, xs, rs, s}:
          tv.go(f, List.append(&2, C.Tm, xs, r), acc)
        case C.TCtr{k, xs, s}:
          tv.go(f, List.append(&2, C.Tm, xs, r), acc)
        case C.TMat{k, h, m, s}:
          tv.go(f, h <> m <> r, acc)
        case C.TEql{a, b, T, s}:
          tv.go(f, a <> b <> T <> r, acc)
        case C.TRwt{e, p, g, s}:
          tv.go(f, e <> p <> g <> r, acc)
        case C.TAnn{x, T, s}:
          tv.go(f, x <> T <> r, acc)
        case t:
          tv.go(f, r, acc)

def tm.vars(t: C.Tm) -> List<&2, U32>:
  tv.go(4294967295n, [t], Nil{})

# Substitution (ClO): each probe numbered in ps (a variable whose index is
# that number) replaced by its term in xs, everywhere in a term, closures'
# environments included (a probe is a free variable: no closure binds it)
type Sb is Data:
  SbH{h: H}
  SbHs{hs: List<&2, H>}
  SbCl{c: Cl}
  SbEm{e: Em}
  SbEv{v: Ev}
  SbBs{bs: List<&2, HB>}
  SbPick{ks: List<&2, U32>, ev: Em, acc: Em}
  SbPk{k: U32, ks: List<&2, U32>, ev: Em, v: Ev, acc: Em}

def sb.h(r: Sb) -> H:
  match r:
    case SbH{h}:
      h
    case _:
      HHol{"bendbis: a substitution's shape", C.NoSp{}}

def sb.hs(r: Sb) -> List<&2, H>:
  match r:
    case SbHs{hs}:
      hs
    case _:
      Nil{}

def sb.cl(r: Sb) -> Cl:
  match r:
    case SbCl{c}:
      c
    case _:
      ClK{HHol{"bendbis: a substitution's shape", C.NoSp{}}}

def sb.em(r: Sb) -> Em:
  match r:
    case SbEm{e}:
      e
    case _:
      EmTip{}

def sb.ev(r: Sb) -> Ev:
  match r:
    case SbEv{v}:
      v
    case _:
      EvNo{}

def sb.bs(r: Sb) -> List<&2, HB>:
  match r:
    case SbBs{bs}:
      bs
    case _:
      Nil{}

def sb.var(ps: List<&2, U32>, xs: List<&2, H>, k: String, +i: U32, s: C.Sp) -> H:
  match ps xs:
    case Con{+p, pr} Con{x, xr}:
      Bool.pick(H, U32.is_eq(p, i), x, sb.var(pr, xr, k, i, s))
    case _ _:
      HVar{k, i, s}

def sb.go(+fuel: Nat, x: Sb, +ps: List<&2, U32>, +xs: List<&2, H>, +md: Bool) -> Sb:
  match fuel x:
    case 0n x:
      x
    case 1n+f SbH{h}:
      match h:
        case HVar{k, i, s}:
          SbH{sb.var(ps, xs, k, i, s)}
        case HVal{k, i, s, v}:
          SbH{HVal{k, i, s, sb.h(sb.go(f, SbH{v}, ps, xs, md))}}
        case HLet{bs, cl, s}:
          SbH{HLet{sb.bs(sb.go(f, SbBs{bs}, ps, xs, md)), sb.cl(sb.go(f, SbCl{cl}, ps, xs, md)), s}}
        case HTyp{g, s}:
          SbH{HTyp{sb.h(sb.go(f, SbH{g}, ps, xs, md)), s}}
        case HMin{a, b, s}:
          SbH{HMin{sb.h(sb.go(f, SbH{a}, ps, xs, md)), sb.h(sb.go(f, SbH{b}, ps, xs, md)), s}}
        case HAll{q, k, i, A, cl, s}:
          SbH{HAll{q, k, i, sb.h(sb.go(f, SbH{A}, ps, xs, md)), sb.cl(sb.go(f, SbCl{cl}, ps, xs, md)), s}}
        case HLam{k, i, cl, s, q}:
          SbH{HLam{k, i, sb.cl(sb.go(f, SbCl{cl}, ps, xs, md)), s, q}}
        case HApp{g, y, s}:
          SbH{HApp{sb.h(sb.go(f, SbH{g}, ps, xs, md)), sb.h(sb.go(f, SbH{y}, ps, xs, md)), s}}
        case HAdt{k, y, r, s}:
          SbH{HAdt{k, sb.hs(sb.go(f, SbHs{y}, ps, xs, md)), r, s}}
        case HCtr{k, y, s}:
          SbH{HCtr{k, sb.hs(sb.go(f, SbHs{y}, ps, xs, md)), s}}
        case HMat{k, a, m, s}:
          SbH{HMat{k, sb.h(sb.go(f, SbH{a}, ps, xs, md)), sb.h(sb.go(f, SbH{m}, ps, xs, md)), s}}
        case HEql{a, b, T, s}:
          SbH{HEql{sb.h(sb.go(f, SbH{a}, ps, xs, md)), sb.h(sb.go(f, SbH{b}, ps, xs, md)), sb.h(sb.go(f, SbH{T}, ps, xs, md)), s}}
        case HRwt{e, p, g, s}:
          SbH{HRwt{sb.h(sb.go(f, SbH{e}, ps, xs, md)), sb.h(sb.go(f, SbH{p}, ps, xs, md)), sb.h(sb.go(f, SbH{g}, ps, xs, md)), s}}
        case HAnn{y, T, s}:
          SbH{HAnn{sb.h(sb.go(f, SbH{y}, ps, xs, md)), sb.h(sb.go(f, SbH{T}, ps, xs, md)), s}}
        case h:
          SbH{h}
    case 1n+f SbHs{hs}:
      match hs:
        case Nil{}:
          SbHs{Nil{}}
        case Con{h, r}:
          SbHs{sb.h(sb.go(f, SbH{h}, ps, xs, md)) <> sb.hs(sb.go(f, SbHs{r}, ps, xs, md))}
    case 1n+f SbBs{bs}:
      match bs:
        case Nil{}:
          SbBs{Nil{}}
        case Con{HB{k, i, q, v}, r}:
          SbBs{HB{k, i, q, sb.h(sb.go(f, SbH{v}, ps, xs, md))} <> sb.bs(sb.go(f, SbBs{r}, ps, xs, md))}
    case 1n+f SbEm{m}:
      match m:
        case EmTip{}:
          SbEm{EmTip{}}
        case EmBin{v, l, r}:
          SbEm{EmBin{sb.ev(sb.go(f, SbEv{v}, ps, xs, md)), sb.em(sb.go(f, SbEm{l}, ps, xs, md)), sb.em(sb.go(f, SbEm{r}, ps, xs, md))}}
    case 1n+f SbEv{v}:
      match v:
        case EvNo{}:
          SbEv{EvNo{}}
        case EvH{h}:
          SbEv{EvH{sb.h(sb.go(f, SbH{h}, ps, xs, md))}}
        case EvP{+p, m}:
          match md:
            case True{}:
              SbEv{EvP{p, sb.em(sb.go(f, SbPick{tv.pats([p], Nil{}), m, EmTip{}}, ps, xs, md))}}
            case False{}:
              SbEv{EvP{p, sb.em(sb.go(f, SbEm{m}, ps, xs, md))}}
    case 1n+f SbCl{c}:
      match c:
        case ClH{ev, i, +b}:
          match md:
            case True{}:
              SbCl{ClH{sb.em(sb.go(f, SbPick{tm.vars(b), ev, EmTip{}}, ps, xs, md)), i, b}}
            case False{}:
              SbCl{ClH{sb.em(sb.go(f, SbEm{ev}, ps, xs, md)), i, b}}
        case ClL{ev, ms, +b}:
          match md:
            case True{}:
              SbCl{ClL{sb.em(sb.go(f, SbPick{tm.vars(b), ev, EmTip{}}, ps, xs, md)), ms, b}}
            case False{}:
              SbCl{ClL{sb.em(sb.go(f, SbEm{ev}, ps, xs, md)), ms, b}}
        case ClExt{t, k, n, ys}:
          SbCl{ClExt{sb.h(sb.go(f, SbH{t}, ps, xs, md)), k, n, sb.hs(sb.go(f, SbHs{ys}, ps, xs, md))}}
        case ClRwt{a, T, s}:
          SbCl{ClRwt{sb.h(sb.go(f, SbH{a}, ps, xs, md)), sb.h(sb.go(f, SbH{T}, ps, xs, md)), s}}
        case ClK{t}:
          SbCl{ClK{sb.h(sb.go(f, SbH{t}, ps, xs, md))}}
        case ClMat{tq, tb, cb, n, ys, k, s}:
          SbCl{ClMat{tq, sb.cl(sb.go(f, SbCl{tb}, ps, xs, md)), sb.cl(sb.go(f, SbCl{cb}, ps, xs, md)), n, sb.hs(sb.go(f, SbHs{ys}, ps, xs, md)), k, s}}
        case ClO{qs, b}:
          SbCl{ClO{qs, sb.h(sb.go(f, SbH{b}, ps, xs, md))}}
        case ClEta{t, B, n}:
          SbCl{ClEta{sb.h(sb.go(f, SbH{t}, ps, xs, md)), sb.cl(sb.go(f, SbCl{B}, ps, xs, md)), n}}

    # only the entries the body reads (tm.vars), each substituted once
    case 1n+f SbPick{ks, +ev, acc}:
      match ks:
        case Nil{}:
          SbEm{acc}
        case Con{+k, r}:
          sb.go(f, SbPk{k, r, ev, em.get(ev, k), acc}, ps, xs, md)
    case 1n+f SbPk{+k, r, ev, v, acc}:
      match v:
        case EvNo{}:
          sb.go(f, SbPick{r, ev, acc}, ps, xs, md)
        case v:
          sb.go(f, SbPick{r, ev, em.set(acc, k, sb.ev(sb.go(f, SbEv{v}, ps, xs, md)))}, ps, xs, md)

def h.sub(t: H, ps: List<&2, U32>, xs: List<&2, H>) -> H:
  sb.h(sb.go(4294967295n, SbH{t}, ps, xs, False{}))

# t with every closure's environment cut to the entries its body reads (each
# value cut the same way): the same meaning (sb.keep), and what h.sub then
# walks; the compiler cuts each ClO body once, when it builds it
def h.keep(t: H) -> H:
  sb.h(sb.go(4294967295n, SbH{t}, Nil{}, Nil{}, True{}))

type Fd is Data:
  FdNo{}
  FdH{h: H}
  FdP{p: C.Pat, ev: Em}

def ev.fd(e: Ev) -> Fd:
  match e:
    case EvNo{}:
      FdNo{}
    case EvH{h}:
      FdH{h}
    case EvP{p, m}:
      FdP{p, m}

def ev.find(ev: Em, +i: U32) -> Fd:
  ev.fd(em.get(ev, i))

# patt_term(q, s): a pattern as the term it binds
def patt.terms(xs: List<&2, C.Pat>, +s: C.Sp) -> List<&2, C.Tm>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{C.PVar{k, i, qq, u}, t}:
      C.TVar{k, i, C.sp.or(s, u)} <> patt.terms(t, s)
    case Con{C.PCtr{k, ys, u}, t}:
      C.TCtr{k, patt.terms(ys, s), C.sp.or(s, u)} <> patt.terms(t, s)

def tm.first(xs: List<&2, C.Tm>) -> C.Tm:
  match xs:
    case Con{x, t}:
      x
    case Nil{}:
      C.TEfq{C.NoSp{}}

def patt.term(q: C.Pat, s: C.Sp) -> C.Tm:
  tm.first(patt.terms([q], s))

# Operators
# ---------

# a Ref spelled ".op": an operator no ": T" named the type of
def is_op(k: String) -> Bool:
  match k:
    case SCon{Chr{46}, t}:
      Bool.not(C.str.has_dot(t))
    case _:
      False{}

def op.text(txt: List<&2, U32>, k: String, s: C.Sp) -> String:
  match s:
    case C.NoSp{}:
      k
    case C.Sp{f, +b, e}:
      T.str(T.slice(txt, b, e))

def op.err(+txt: List<&2, U32>, k: String, +s: C.Sp) -> C.Er:
  C.Er{"a type for this operator (write (a " ++ op.text(txt, k, s) ++ " b : Nat))", None{}, s, txt,
    Some{"Note: we broke this after launch, sorry. Until 2.0.16 a bare operator meant Nat.\nThat was a bug: operators demand annotation. Wrap the expression and it'll work again."}}

# The machine
# -----------

# a node term_higher rebuilds once its parts are read
type Sh is Data:
  ShTyp{s: C.Sp}
  ShMin{s: C.Sp}
  ShAll{q: C.Q, k: String, i: U32, ev: Em, B: C.Tm, s: C.Sp}
  ShApp{s: C.Sp}
  ShAdt{k: String, r: List<&2, String>, s: C.Sp}
  ShCtr{k: String, s: C.Sp}
  ShMat{k: String, s: C.Sp}
  ShEql{s: C.Sp}
  ShRwt{s: C.Sp}
  ShAnn{s: C.Sp}
  ShLet{ms: List<&2, Bm>, ev: Em, f: C.Tm, s: C.Sp}


# a node term_lower rebuilds once its parts are lowered
type Lsh is Data:
  LTyp{s: C.Sp}
  LMin{s: C.Sp}
  LAll{q: C.Q, k: String, d: U32, s: C.Sp}
  LLam{k: String, d: U32, s: C.Sp, q: C.Q}
  LApp{s: C.Sp}
  LAdt{k: String, r: List<&2, String>, s: C.Sp}
  LCtr{k: String, s: C.Sp}
  LMat{k: String, s: C.Sp}
  LEql{s: C.Sp}
  LRwt{s: C.Sp}
  LAnn{s: C.Sp}
  LLet{ms: List<&2, Bm>, d: U32, s: C.Sp}

# a part to lower: an HTerm, or a closure applied (to fresh variables)
type Lt is Data:
  LtH{h: H, d: U32}
  LtC{cl: Cl, x: H, d: U32}
  LtCL{cl: Cl, xs: List<&2, H>, d: U32}

type HJ is Data:
  JH{t: C.Tm, ev: Em}
  JHs{ts: List<&2, C.Tm>, ev: Em, acc: List<&2, H>}
  JHs2{r: HR, ts: List<&2, C.Tm>, ev: Em, acc: List<&2, H>}
  JHk{r: HR, sh: Sh}
  JBeta{f: H, x: H, s: C.Sp}
  JApply{cl: Cl, x: H}
  JApplyL{cl: Cl, xs: List<&2, H>}
  JTApply{f: H, x: H, s: C.Sp}
  JTA2{g: H, x: H, s: C.Sp}
  JExt{one: Bool, t: H, k: String, n: U32, xs: List<&2, H>}
  JVar{cell: Bool, fd: Fd, k: String, s: C.Sp}
  JRef{op: Bool, k: String, s: C.Sp, b: Bool}
  JL{h: H, d: U32}
  JLs{ts: List<&2, Lt>, acc: List<&2, C.Tm>}
  JLs2{r: HR, ts: List<&2, Lt>, acc: List<&2, C.Tm>}
  JLB{r: HR, d: U32}
  JLk{sh: Lsh, r: HR}
  JH1{r: HR, sh: Sh}
  JH2{a: HR, b: HR, sh: Sh}
  JH3{a: HR, b: HR, c: HR, sh: Sh}
  JL1{r: HR, sh: Lsh}
  JL2{a: HR, b: HR, sh: Lsh}
  JL3{a: HR, b: HR, c: HR, sh: Lsh}

def bnd.metas(bs: List<&2, C.Bnd>) -> List<&2, Bm>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{C.Bnd{k, i, q, v}, t}:
      Bm{k, i, q} <> bnd.metas(t)

def bnd.vals(bs: List<&2, C.Bnd>) -> List<&2, C.Tm>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{C.Bnd{k, i, q, v}, t}:
      v <> bnd.vals(t)

def hb.zip(ms: List<&2, Bm>, hs: List<&2, H>) -> List<&2, HB>:
  match ms hs:
    case Con{Bm{k, i, q}, m} Con{h, t}:
      HB{k, i, q, h} <> hb.zip(m, t)
    case _ _:
      Nil{}

def hb.metas(bs: List<&2, HB>) -> List<&2, Bm>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{HB{k, i, q, v}, t}:
      Bm{k, i, q} <> hb.metas(t)

def hb.tasks(bs: List<&2, HB>, +d: U32) -> List<&2, Lt>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{HB{k, i, q, v}, t}:
      LtH{v, d} <> hb.tasks(t, d)

# the Let body's variables, Var(k_j, d + j)
def let.vars(ms: List<&2, Bm>, +d: U32) -> List<&2, H>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Bm{k, i, q}, t}:
      HVar{k, d, C.NoSp{}} <> let.vars(t, (d + 1 : U32))

# the Let closure's environment: each binding's index to its value
def let.bind(ms: List<&2, Bm>, xs: List<&2, H>, ev: Em) -> Em:
  match ms xs:
    case Con{Bm{k, +i, q}, m} Con{x, t}:
      let.bind(m, t, em.set(ev, i, EvH{x}))
    case _ _:
      ev

def bnds.zip(ms: List<&2, Bm>, +d: U32, ts: List<&2, C.Tm>) -> List<&2, C.Bnd>:
  match ms ts:
    case Con{Bm{k, i, q}, m} Con{t, r}:
      C.Bnd{k, d, q, t} <> bnds.zip(m, (d + 1 : U32), r)
    case _ _:
      Nil{}

# rebuild a higher node from its parts (the App's beta step is the machine's)
def h.build(sh: Sh, hs: List<&2, H>) -> H:
  match sh hs:
    case ShTyp{s} Con{g, t}:
      HTyp{g, s}
    case ShMin{s} Con{a, Con{b, t}}:
      HMin{a, b, s}
    case ShAll{q, k, +i, ev, B, s} Con{A, t}:
      HAll{q, k, i, A, ClH{ev, i, B}, s}
    case ShAdt{k, r, s} xs:
      HAdt{k, xs, r, s}
    case ShCtr{k, s} xs:
      HCtr{k, xs, s}
    case ShMat{k, s} Con{h, Con{m, t}}:
      HMat{k, h, m, s}
    case ShEql{s} Con{a, Con{b, Con{A, t}}}:
      HEql{a, b, A, s}
    case ShRwt{s} Con{e, Con{p, Con{f, t}}}:
      HRwt{e, p, f, s}
    case ShAnn{s} Con{x, Con{A, t}}:
      HAnn{x, A, s}
    case ShLet{+ms, ev, f, s} vs:
      HLet{hb.zip(ms, vs), ClL{ev, ms, f}, s}
    case _ _:
      HEfq{C.NoSp{}}

# h.build for a node of one, two or three parts, read straight into the
# node (no list of parts: JH1..JH3 hold the parts' results; the first
# error, left to right, is the answer, as JHs's)
def h.b1(sh: Sh, a: H) -> H:
  match sh:
    case ShTyp{s}:
      HTyp{a, s}
    case ShAll{q, k, +i, ev, B, s}:
      HAll{q, k, i, a, ClH{ev, i, B}, s}
    case _:
      HEfq{C.NoSp{}}

def h.b2(sh: Sh, a: H, b: H) -> H:
  match sh:
    case ShMin{s}:
      HMin{a, b, s}
    case ShMat{k, s}:
      HMat{k, a, b, s}
    case ShAnn{s}:
      HAnn{a, b, s}
    case _:
      HEfq{C.NoSp{}}

def h.b3(sh: Sh, a: H, b: H, c: H) -> H:
  match sh:
    case ShEql{s}:
      HEql{a, b, c, s}
    case ShRwt{s}:
      HRwt{a, b, c, s}
    case _:
      HEfq{C.NoSp{}}

# t.build's, the same way (JL1..JL3)
def t.b1(sh: Lsh, a: C.Tm) -> C.Tm:
  match sh:
    case LTyp{s}:
      C.TTyp{a, s}
    case LLam{k, d, s, q}:
      C.TLam{k, d, a, s, q}
    case _:
      C.TEfq{C.NoSp{}}

def t.b2(sh: Lsh, a: C.Tm, b: C.Tm) -> C.Tm:
  match sh:
    case LMin{s}:
      C.TMin{a, b, s}
    case LAll{q, k, d, s}:
      C.TAll{q, k, d, a, b, s}
    case LApp{s}:
      C.TApp{a, b, s}
    case LMat{k, s}:
      C.TMat{k, a, b, s}
    case LAnn{s}:
      C.TAnn{a, b, s}
    case _:
      C.TEfq{C.NoSp{}}

def t.b3(sh: Lsh, a: C.Tm, b: C.Tm, c: C.Tm) -> C.Tm:
  match sh:
    case LEql{s}:
      C.TEql{a, b, c, s}
    case LRwt{s}:
      C.TRwt{a, b, c, s}
    case _:
      C.TEfq{C.NoSp{}}

# the last of a Let's lowered parts is its body
def let.body(ts: List<&2, C.Tm>, n: U32) -> C.Tm:
  match ts:
    case Nil{}:
      C.TEfq{C.NoSp{}}
    case Con{t, Nil{}}:
      t
    case Con{t, r}:
      let.body(r, n)

def t.build(sh: Lsh, +ts: List<&2, C.Tm>) -> C.Tm:
  match sh ts:
    case LTyp{s} Con{g, t}:
      C.TTyp{g, s}
    case LMin{s} Con{a, Con{b, t}}:
      C.TMin{a, b, s}
    case LAll{q, k, d, s} Con{A, Con{B, t}}:
      C.TAll{q, k, d, A, B, s}
    case LLam{k, d, s, q} Con{f, t}:
      C.TLam{k, d, f, s, q}
    case LApp{s} Con{f, Con{x, t}}:
      C.TApp{f, x, s}
    case LAdt{k, r, s} xs:
      C.TAdt{k, xs, r, s}
    case LCtr{k, s} xs:
      C.TCtr{k, xs, s}
    case LMat{k, s} Con{h, Con{m, t}}:
      C.TMat{k, h, m, s}
    case LEql{s} Con{a, Con{b, Con{A, t}}}:
      C.TEql{a, b, A, s}
    case LRwt{s} Con{e, Con{p, Con{f, t}}}:
      C.TRwt{e, p, f, s}
    case LAnn{s} Con{x, Con{A, t}}:
      C.TAnn{x, A, s}
    case LLet{+ms, +d, s} ts:
      +n = U32.from_nat(List.length(&2, Bm, ms))
      C.TLet{bnds.zip(ms, d, ts), let.body(ts, n), s}
    case _ _:
      C.TEfq{C.NoSp{}}

def lt.hs(hs: List<&2, H>, +d: U32) -> List<&2, Lt>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      LtH{h, d} <> lt.hs(t, d)

def hm.go(+fuel: Nat, +txt: List<&2, U32>, j: HJ) -> HR:
  match fuel j:
    case 0n _:
      HRE{C.ErRaw{"bendbis: term_higher ran out of fuel"}}
    case 1n+p JHs{ts, +ev, acc}:
      match ts:
        case Nil{}:
          HRHs{List.reverse(&2, H, acc)}
        case Con{t, r}:
          hm.go(p, txt, JHs2{hm.go(p, txt, JH{t, ev}), r, ev, acc})
    case 1n+p JHs2{r, ts, ev, acc}:
      match r:
        case HRH{h}:
          hm.go(p, txt, JHs{ts, ev, h <> acc})
        case HRE{e}:
          HRE{e}
        case _:
          HRE{C.ErRaw{"bendbis: JHs2"}}
    case 1n+p JHk{r, sh}:
      match r:
        case HRHs{hs}:
          match hs sh:
            case Con{f, Con{x, Nil{}}} ShApp{s}:
              hm.go(p, txt, JBeta{f, x, s})
            case hs sh:
              HRH{h.build(sh, hs)}
        case HRE{e}:
          HRE{e}
        case _:
          HRE{C.ErRaw{"bendbis: JHk"}}
    case 1n+p JBeta{f, x, s}:
      match f:
        case HLam{k, i, cl, u, q}:
          hm.go(p, txt, JApply{cl, x})
        case f:
          HRH{HApp{f, x, s}}
    # a closure applied (term_apply's f.f(x)), and term_apply
    case 1n+p JApply{cl, x}:
      match cl:
        case ClH{ev, +i, b}:
          hm.go(p, txt, JH{b, em.set(ev, i, EvH{x})})
        case ClL{ev, ms, b}:
          hm.go(p, txt, JApplyL{ClL{ev, ms, b}, [x]})
        case ClExt{t, k, +n, xs}:
          hm.go(p, txt, JExt{U32.is_eq(n, 1), t, k, n, x <> xs})
        case ClRwt{a, A, s}:
          HRH{HAll{C.QL{}, "e", 0, HEql{a, x, A, C.NoSp{}}, ClK{HTyp{HQua{C.QL{}, C.NoSp{}}, C.NoSp{}}}, s}}
        case ClK{t}:
          HRH{t}
        case ClMat{tq, tb, cb, n, xs, k, s}:
          HRE{C.ErRaw{"bendbis: a check-mat goal opened without the book"}}
        case ClO{ps, b}:
          HRH{h.sub(b, ps, [x])}
        case ClEta{t, B, n}:
          HRH{HApp{t, x, C.NoSp{}}}
    case 1n+p JApplyL{cl, xs}:
      match cl:
        case ClL{ev, ms, b}:
          hm.go(p, txt, JH{b, let.bind(ms, xs, ev)})
        case ClO{ps, b}:
          HRH{h.sub(b, ps, xs)}
        case _:
          HRE{C.ErRaw{"bendbis: a let closure expected"}}
    case 1n+p JExt{one, t, k, n, xs}:
      match one:
        case True{}:
          hm.go(p, txt, JTApply{t, HCtr{k, List.reverse(&2, H, xs), C.NoSp{}}, C.NoSp{}})
        case False{}:
          HRH{HLam{"_", 0, ClExt{t, k, (n - 1 : U32), xs}, C.NoSp{}, C.QL{}}}
    case 1n+p JTApply{f, x, s}:
      hm.go(p, txt, JTA2{h.strip(f), x, s})
    case 1n+p JTA2{g, x, s}:
      match g:
        case HLam{k, i, cl, u, q}:
          hm.go(p, txt, JApply{cl, x})
        case g:
          HRH{HApp{g, x, s}}
    case 1n+p JVar{cell, fd, +k, +s}:
      match cell:
        case True{}:
          HRH{HVar{k, C.MINUS(), s}}
        case False{}:
          match fd:
            case FdNo{}:
              HRH{HRef{k, s, False{}}}
            case FdH{h}:
              HRH{h.adopt(h, s)}
            case FdP{q, e}:
              hm.go(p, txt, JH{patt.term(q, s), e})
    case 1n+p JRef{op, +k, +s, b}:
      match op:
        case True{}:
          HRE{op.err(txt, k, s)}
        case False{}:
          HRH{HRef{k, s, b}}
    case 1n+p JH{t, +ev}:
      match t:
        case C.TVar{k, +i, s}:
          hm.go(p, txt, JVar{U32.is_eq(i, C.MINUS()), ev.find(ev, i), k, s})
        case C.TVr{k, i, +s, r}:
          HRH{HRef{r, s, False{}}}
        case C.TRef{+k, s, b}:
          hm.go(p, txt, JRef{is_op(k), k, s, b})
        case C.TSub{i, v, f, s}:
          hm.go(p, txt, JH{f, em.set(ev, i, EvP{v, ev})})
        case C.TLet{+bs, f, s}:
          hm.go(p, txt, JHk{hm.go(p, txt, JHs{bnd.vals(bs), ev, Nil{}}), ShLet{bnd.metas(bs), ev, f, s}})
        case C.TTyp{g, s}:
          hm.go(p, txt, JH1{hm.go(p, txt, JH{g, ev}), ShTyp{s}})
        case C.TQnt{s}:
          HRH{HQnt{s}}
        case C.TQua{q, s}:
          HRH{HQua{q, s}}
        case C.TMin{a, b, s}:
          hm.go(p, txt, JH2{hm.go(p, txt, JH{a, ev}), hm.go(p, txt, JH{b, ev}), ShMin{s}})
        case C.TAll{q, k, i, A, B, s}:
          hm.go(p, txt, JH1{hm.go(p, txt, JH{A, ev}), ShAll{q, k, i, ev, B, s}})
        case C.TLam{k, +i, f, s, q}:
          HRH{HLam{k, i, ClH{ev, i, f}, s, q}}
        case C.TApp{f, x, s}:
          hm.go(p, txt, JH2{hm.go(p, txt, JH{f, ev}), hm.go(p, txt, JH{x, ev}), ShApp{s}})
        case C.TAdt{k, xs, r, s}:
          hm.go(p, txt, JHk{hm.go(p, txt, JHs{xs, ev, Nil{}}), ShAdt{k, r, s}})
        case C.TCtr{k, xs, s}:
          hm.go(p, txt, JHk{hm.go(p, txt, JHs{xs, ev, Nil{}}), ShCtr{k, s}})
        case C.TNat{v, s}:
          HRH{HNat{v, s}}
        case C.TU32{v, s}:
          HRH{HU32{v, s}}
        case C.TF32{v, s}:
          HRH{HF32{v, s}}
        case C.TStr{v, s}:
          HRH{HStr{v, s}}
        case C.TMat{k, h, m, s}:
          hm.go(p, txt, JH2{hm.go(p, txt, JH{h, ev}), hm.go(p, txt, JH{m, ev}), ShMat{k, s}})
        case C.TEfq{s}:
          HRH{HEfq{s}}
        case C.TEql{a, b, A, s}:
          hm.go(p, txt, JH3{hm.go(p, txt, JH{a, ev}), hm.go(p, txt, JH{b, ev}), hm.go(p, txt, JH{A, ev}), ShEql{s}})
        case C.TRfl{s}:
          HRH{HRfl{s}}
        case C.TRwt{e, m, f, s}:
          hm.go(p, txt, JH3{hm.go(p, txt, JH{e, ev}), hm.go(p, txt, JH{m, ev}), hm.go(p, txt, JH{f, ev}), ShRwt{s}})
        case C.THol{k, s}:
          HRH{HHol{k, s}}
        case C.TAnn{x, A, s}:
          hm.go(p, txt, JH2{hm.go(p, txt, JH{x, ev}), hm.go(p, txt, JH{A, ev}), ShAnn{s}})
    case 1n+p JLs{ts, acc}:
      match ts:
        case Nil{}:
          HRTs{List.reverse(&2, C.Tm, acc)}
        case Con{LtH{h, d}, r}:
          hm.go(p, txt, JLs2{hm.go(p, txt, JL{h, d}), r, acc})
        case Con{LtC{cl, x, d}, r}:
          hm.go(p, txt, JLs2{hm.go(p, txt, JLB{hm.go(p, txt, JApply{cl, x}), d}), r, acc})
        case Con{LtCL{cl, xs, d}, r}:
          hm.go(p, txt, JLs2{hm.go(p, txt, JLB{hm.go(p, txt, JApplyL{cl, xs}), d}), r, acc})
    case 1n+p JLs2{r, ts, acc}:
      match r:
        case HRT{t}:
          hm.go(p, txt, JLs{ts, t <> acc})
        case HRE{e}:
          HRE{e}
        case _:
          HRE{C.ErRaw{"bendbis: JLs2"}}
    case 1n+p JLB{r, d}:
      match r:
        case HRH{h}:
          hm.go(p, txt, JL{h, d})
        case HRE{e}:
          HRE{e}
        case _:
          HRE{C.ErRaw{"bendbis: JLB"}}
    case 1n+p JLk{sh, r}:
      match r:
        case HRTs{ts}:
          HRT{t.build(sh, ts)}
        case HRE{e}:
          HRE{e}
        case _:
          HRE{C.ErRaw{"bendbis: JLk"}}
    case 1n+p JH1{r, sh}:
      match r:
        case HRH{a}:
          HRH{h.b1(sh, a)}
        case HRE{e}:
          HRE{e}
        case _:
          HRE{C.ErRaw{"bendbis: JH1"}}
    case 1n+p JH2{ra, rb, sh}:
      match ra rb sh:
        case HRH{f} HRH{x} ShApp{s}:
          hm.go(p, txt, JBeta{f, x, s})
        case HRH{a} HRH{b} sh:
          HRH{h.b2(sh, a, b)}
        case HRE{e} _ _:
          HRE{e}
        case _ HRE{e} _:
          HRE{e}
        case _ _ _:
          HRE{C.ErRaw{"bendbis: JH2"}}
    case 1n+p JH3{ra, rb, rc, sh}:
      match ra rb rc:
        case HRH{a} HRH{b} HRH{c}:
          HRH{h.b3(sh, a, b, c)}
        case HRE{e} _ _:
          HRE{e}
        case _ HRE{e} _:
          HRE{e}
        case _ _ HRE{e}:
          HRE{e}
        case _ _ _:
          HRE{C.ErRaw{"bendbis: JH3"}}
    case 1n+p JL1{r, sh}:
      match r:
        case HRT{a}:
          HRT{t.b1(sh, a)}
        case HRE{e}:
          HRE{e}
        case _:
          HRE{C.ErRaw{"bendbis: JL1"}}
    case 1n+p JL2{ra, rb, sh}:
      match ra rb:
        case HRT{a} HRT{b}:
          HRT{t.b2(sh, a, b)}
        case HRE{e} _:
          HRE{e}
        case _ HRE{e}:
          HRE{e}
        case _ _:
          HRE{C.ErRaw{"bendbis: JL2"}}
    case 1n+p JL3{ra, rb, rc, sh}:
      match ra rb rc:
        case HRT{a} HRT{b} HRT{c}:
          HRT{t.b3(sh, a, b, c)}
        case HRE{e} _ _:
          HRE{e}
        case _ HRE{e} _:
          HRE{e}
        case _ _ HRE{e}:
          HRE{e}
        case _ _ _:
          HRE{C.ErRaw{"bendbis: JL3"}}
    case 1n+p JL{h, +d}:
      match h:
        case HVar{k, i, s}:
          HRT{C.TVar{k, i, s}}
        case HVal{k, i, s, v}:
          hm.go(p, txt, JL{v, d})
        case HRef{k, s, b}:
          HRT{C.TRef{k, s, b}}
        case HLet{+bs, cl, s}:
          +ms = hb.metas(bs)
          hm.go(p, txt, JLk{LLet{ms, d, s}, hm.go(p, txt, JLs{List.append(&2, Lt, hb.tasks(bs, d), [LtCL{cl, let.vars(ms, d), (d + U32.from_nat(List.length(&2, Bm, ms)) : U32)}]), Nil{}})})
        case HTyp{g, s}:
          hm.go(p, txt, JL1{hm.go(p, txt, JL{g, d}), LTyp{s}})
        case HQnt{s}:
          HRT{C.TQnt{s}}
        case HQua{q, s}:
          HRT{C.TQua{q, s}}
        case HMin{a, b, s}:
          hm.go(p, txt, JL2{hm.go(p, txt, JL{a, d}), hm.go(p, txt, JL{b, d}), LMin{s}})
        case HAll{q, +k, i, A, cl, s}:
          hm.go(p, txt, JL2{hm.go(p, txt, JL{A, d}), hm.go(p, txt, JLB{hm.go(p, txt, JApply{cl, HVar{k, d, C.NoSp{}}}), (d + 1 : U32)}), LAll{q, k, d, s}})
        case HLam{+k, i, cl, s, q}:
          hm.go(p, txt, JL1{hm.go(p, txt, JLB{hm.go(p, txt, JApply{cl, HVar{k, d, C.NoSp{}}}), (d + 1 : U32)}), LLam{k, d, s, q}})
        case HApp{f, x, s}:
          hm.go(p, txt, JL2{hm.go(p, txt, JL{f, d}), hm.go(p, txt, JL{x, d}), LApp{s}})
        case HAdt{k, xs, r, s}:
          hm.go(p, txt, JLk{LAdt{k, r, s}, hm.go(p, txt, JLs{lt.hs(xs, d), Nil{}})})
        case HCtr{k, xs, s}:
          hm.go(p, txt, JLk{LCtr{k, s}, hm.go(p, txt, JLs{lt.hs(xs, d), Nil{}})})
        case HBig{v, s}:
          HRT{C.THol{Nat.show(v) ++ "n", s}}
        case HNat{v, s}:
          HRT{C.TNat{v, s}}
        case HU32{v, s}:
          HRT{C.TU32{v, s}}
        case HF32{v, s}:
          HRT{C.TF32{v, s}}
        case HStr{v, s}:
          HRT{C.TStr{v, s}}
        case HMat{k, a, m, s}:
          hm.go(p, txt, JL2{hm.go(p, txt, JL{a, d}), hm.go(p, txt, JL{m, d}), LMat{k, s}})
        case HEfq{s}:
          HRT{C.TEfq{s}}
        case HEql{a, b, A, s}:
          hm.go(p, txt, JL3{hm.go(p, txt, JL{a, d}), hm.go(p, txt, JL{b, d}), hm.go(p, txt, JL{A, d}), LEql{s}})
        case HRfl{s}:
          HRT{C.TRfl{s}}
        case HRwt{e, m, f, s}:
          hm.go(p, txt, JL3{hm.go(p, txt, JL{e, d}), hm.go(p, txt, JL{m, d}), hm.go(p, txt, JL{f, d}), LRwt{s}})
        case HHol{k, s}:
          HRT{C.THol{k, s}}
        case HAnn{x, A, s}:
          hm.go(p, txt, JL2{hm.go(p, txt, JL{x, d}), hm.go(p, txt, JL{A, d}), LAnn{s}})

# The normal form in one walk
# ---------------------------

# nf(t) = term_lower(term_higher(t)) for a def body with no bare operator
# (body.ops below decides, P.norm.by in PHelp.bend picks). An operator's is
# the one error term_higher throws, so on such a body the machine above
# answers HRT, and each node's normal form can be read in one walk, outside
# in, instead of a higher node, and a closure a binder, that term_lower then
# opens: a Var at its environment entry (a binder's Var(k, d), or a Sub's
# pattern, read in the environment the Sub saw), a Lam's or an All's body
# under Var(k, d) at depth d + 1, a Let's body under its bindings' vars at
# d + n, a Sub's body under its pattern. The environment is the machine's,
# its entries made by the same em.set calls, so an App whose head may turn
# into a Lam (the beta step, the one place term_higher puts a term for a
# variable) is the machine's whole (nf.slow), at the same environment and
# depth. The order of the work differs, which only an error could show.
type NJ is Data:
  NjT{t: C.Tm, ev: Em, d: U32}
  NjTs{ts: List<&2, C.Tm>, ev: Em, d: U32}
  NjFd{fd: Fd, k: String, s: C.Sp, d: U32}
  NjA{f: C.Tm, x: C.Tm, s: C.Sp, ev: Em, d: U32}
  NjR{r: HR}

# the machine on t, in ev at depth d (no operator below: the text an
# operator's error quotes is not read)
def nf.slow(t: C.Tm, ev: Em, d: U32) -> HR:
  hm.go(4294967295n, Nil{}, JLB{hm.go(4294967295n, Nil{}, JH{t, ev}), d})

# whether term_higher may make t a Lam: a Lam, under Subs, or an App's head
# (a beta step's answer). A Var is not: nf's entries are binders' Vars and
# patterns, whose terms are Vars and Ctrs
def may.lam(t: C.Tm) -> Bool:
  match t:
    case C.TLam{k, i, f, s, q}:
      True{}
    case C.TSub{i, v, f, s}:
      may.lam(f)
    case C.TApp{f, x, s}:
      may.lam(f)
    case _:
      False{}

# a Var's step: a share cell's Var as it is, else its entry
def nf.vj(cell: Bool, k: String, +i: U32, s: C.Sp, +ev: Em, d: U32) -> NJ:
  match cell:
    case True{}:
      NjR{HRT{C.TVar{k, i, s}}}
    case False{}:
      NjFd{ev.find(ev, i), k, s, d}

# an App's step: the machine's when its head may become a Lam
def nf.aj(z: Bool, f: C.Tm, x: C.Tm, s: C.Sp, ev: Em, d: U32) -> NJ:
  match z:
    case True{}:
      NjR{nf.slow(C.TApp{f, x, s}, ev, d)}
    case False{}:
      NjA{f, x, s, ev, d}

# a Ref: an operator here is a bug of body.ops (loud, never a wrong term)
def nf.ref(z: Bool, k: String, s: C.Sp, b: Bool) -> HR:
  match z:
    case True{}:
      HRE{C.ErRaw{"bendbis: nf met an operator (body.ops missed it)"}}
    case False{}:
      HRT{C.TRef{k, s, b}}

# an entry's HTerm (its span adopted) lowered at d: a binder's Var at once
def nf.h(h: H, +d: U32) -> HR:
  match h:
    case HVar{k, i, s}:
      HRT{C.TVar{k, i, s}}
    case h:
      hm.go(4294967295n, Nil{}, JL{h, d})

# a node rebuilt from its parts' answers (the first error, left to right,
# is the answer, as term_lower's JL1..JL3 and JLs)
def nf.k1(r: HR, sh: Lsh) -> HR:
  match r:
    case HRT{a}:
      HRT{t.b1(sh, a)}
    case HRE{e}:
      HRE{e}
    case _:
      HRE{C.ErRaw{"bendbis: nf.k1"}}

def nf.k2(ra: HR, rb: HR, sh: Lsh) -> HR:
  match ra rb:
    case HRT{a} HRT{b}:
      HRT{t.b2(sh, a, b)}
    case HRE{e} _:
      HRE{e}
    case _ HRE{e}:
      HRE{e}
    case _ _:
      HRE{C.ErRaw{"bendbis: nf.k2"}}

def nf.k3(ra: HR, rb: HR, rc: HR, sh: Lsh) -> HR:
  match ra rb rc:
    case HRT{a} HRT{b} HRT{c}:
      HRT{t.b3(sh, a, b, c)}
    case HRE{e} _ _:
      HRE{e}
    case _ HRE{e} _:
      HRE{e}
    case _ _ HRE{e}:
      HRE{e}
    case _ _ _:
      HRE{C.ErRaw{"bendbis: nf.k3"}}

def nf.ks(r: HR, sh: Lsh) -> HR:
  match r:
    case HRTs{ts}:
      HRT{t.build(sh, ts)}
    case HRE{e}:
      HRE{e}
    case _:
      HRE{C.ErRaw{"bendbis: nf.ks"}}

def nf.cons(ra: HR, rb: HR) -> HR:
  match ra rb:
    case HRT{a} HRTs{xs}:
      HRTs{a <> xs}
    case HRE{e} _:
      HRE{e}
    case _ HRE{e}:
      HRE{e}
    case _ _:
      HRE{C.ErRaw{"bendbis: nf.cons"}}

# a Let: its values at d, its body under its bindings' Vars at d + n (as
# t.build's LLet: bnds.zip numbers them d, d + 1, ..)
def nf.let(rv: HR, rb: HR, ms: List<&2, Bm>, +d: U32, s: C.Sp) -> HR:
  match rv rb:
    case HRTs{vs} HRT{b}:
      HRT{C.TLet{bnds.zip(ms, d, vs), b, s}}
    case HRE{e} _:
      HRE{e}
    case _ HRE{e}:
      HRE{e}
    case _ _:
      HRE{C.ErRaw{"bendbis: nf.let"}}

def nf.go(+fuel: Nat, j: NJ) -> HR:
  match fuel j:
    case 0n _:
      HRE{C.ErRaw{"bendbis: term_higher ran out of fuel"}}
    case 1n+p NjR{r}:
      r
    case 1n+p NjTs{ts, +ev, +d}:
      match ts:
        case Nil{}:
          HRTs{Nil{}}
        case Con{t, r}:
          nf.cons(nf.go(p, NjT{t, ev, d}), nf.go(p, NjTs{r, ev, d}))
    case 1n+p NjFd{fd, k, +s, +d}:
      match fd:
        case FdNo{}:
          HRT{C.TRef{k, s, False{}}}
        case FdH{h}:
          nf.h(h.adopt(h, s), d)
        case FdP{q, e}:
          nf.go(p, NjT{patt.term(q, s), e, d})
    case 1n+p NjA{f, x, s, +ev, +d}:
      nf.k2(nf.go(p, NjT{f, ev, d}), nf.go(p, NjT{x, ev, d}), LApp{s})
    case 1n+p NjT{t, +ev, +d}:
      match t:
        case C.TVar{k, +i, s}:
          nf.go(p, nf.vj(U32.is_eq(i, C.MINUS()), k, i, s, ev, d))
        case C.TVr{k, i, s, r}:
          HRT{C.TRef{r, s, False{}}}
        case C.TRef{+k, s, b}:
          nf.ref(is_op(k), k, s, b)
        case C.TSub{+i, v, f, s}:
          nf.go(p, NjT{f, em.set(ev, i, EvP{v, ev}), d})
        case C.TLet{+bs, f, s}:
          +ms = bnd.metas(bs)
          +n = U32.from_nat(List.length(&2, Bm, ms))
          nf.let(nf.go(p, NjTs{bnd.vals(bs), ev, d}), nf.go(p, NjT{f, let.bind(ms, let.vars(ms, d), ev), (d + n : U32)}), ms, d, s)
        case C.TTyp{g, s}:
          nf.k1(nf.go(p, NjT{g, ev, d}), LTyp{s})
        case C.TQnt{s}:
          HRT{C.TQnt{s}}
        case C.TQua{q, s}:
          HRT{C.TQua{q, s}}
        case C.TMin{a, b, s}:
          nf.k2(nf.go(p, NjT{a, ev, d}), nf.go(p, NjT{b, ev, d}), LMin{s})
        case C.TAll{q, +k, +i, A, B, s}:
          nf.k2(nf.go(p, NjT{A, ev, d}), nf.go(p, NjT{B, em.set(ev, i, EvH{HVar{k, d, C.NoSp{}}}), (d + 1 : U32)}), LAll{q, k, d, s})
        case C.TLam{+k, +i, f, s, q}:
          nf.k1(nf.go(p, NjT{f, em.set(ev, i, EvH{HVar{k, d, C.NoSp{}}}), (d + 1 : U32)}), LLam{k, d, s, q})
        case C.TApp{+f, x, s}:
          nf.go(p, nf.aj(may.lam(f), f, x, s, ev, d))
        case C.TAdt{k, xs, r, s}:
          nf.ks(nf.go(p, NjTs{xs, ev, d}), LAdt{k, r, s})
        case C.TCtr{k, xs, s}:
          nf.ks(nf.go(p, NjTs{xs, ev, d}), LCtr{k, s})
        case C.TNat{v, s}:
          HRT{C.TNat{v, s}}
        case C.TU32{v, s}:
          HRT{C.TU32{v, s}}
        case C.TF32{v, s}:
          HRT{C.TF32{v, s}}
        case C.TStr{v, s}:
          HRT{C.TStr{v, s}}
        case C.TMat{k, h, m, s}:
          nf.k2(nf.go(p, NjT{h, ev, d}), nf.go(p, NjT{m, ev, d}), LMat{k, s})
        case C.TEfq{s}:
          HRT{C.TEfq{s}}
        case C.TEql{a, b, A, s}:
          nf.k3(nf.go(p, NjT{a, ev, d}), nf.go(p, NjT{b, ev, d}), nf.go(p, NjT{A, ev, d}), LEql{s})
        case C.TRfl{s}:
          HRT{C.TRfl{s}}
        case C.TRwt{e, m, f, s}:
          nf.k3(nf.go(p, NjT{e, ev, d}), nf.go(p, NjT{m, ev, d}), nf.go(p, NjT{f, ev, d}), LRwt{s})
        case C.THol{k, s}:
          HRT{C.THol{k, s}}
        case C.TAnn{x, A, s}:
          nf.k2(nf.go(p, NjT{x, ev, d}), nf.go(p, NjT{A, ev, d}), LAnn{s})

def nf.old(t: C.Tm) -> HR:
  nf.go(4294967295n, NjT{t, EmTip{}, 0})

# The normal form on one environment, threaded
# --------------------------------------------
# nf.go's environment is a persistent trie that every job holding it
# shares: each Var's lookup walks shared nodes (each step counts its
# fields up and its node down) and each binder copies a path. nu.go means
# the same (nf, below, is nf.old's answer on every term) on one
# environment that only one job holds at a time: a binder or a Sub sets
# its entry, the body is normalized, the entry the binder found is put
# back, and the environment goes on to the next part. Its nodes are never
# shared, so a lookup or a set takes and rebuilds them in place. An entry
# is a binder's Var(k, d) (NeB: nf.go's EvH{HVar{k, d}}), an HTerm (NeH),
# or a Sub's pattern already read in the environment the Sub saw (NeT, a
# template: each pattern variable with its entry there, Tp). nf.go reads a
# Sub's pattern in that environment at each occurrence (EvP{v, ev}); the
# entries it reads there are the template's, so the terms are the same.
# An App whose head may become a Lam is the machine's (nf.slow), on an Em
# made of the entries of the App's variables (the same answer: the machine
# reads its environment only at the term's variables, and reads a Sub's
# pattern only at the pattern's).

# a Sub's pattern, each variable with its entry where the Sub was
type Tp is Data:
  TpVar{k: String, i: U32, q: C.Q, u: C.Sp, e: Nl}
  TpCtr{k: String, xs: List<&2, Tp>, u: C.Sp}

# an entry as a lookup answers it
type Nl is Data:
  NlNo{}
  NlB{k: String, d: U32}
  NlH{h: H}
  NlT{t: Tp}

# an entry as the environment holds it
type Ne is Data:
  NeNo{}
  NeB{k: String, d: U32}
  NeH{h: H}
  NeT{t: Tp}

# the environment: an Array of n = 2^d entries, index i's entry at its key
# below o (nu.key). The parser numbers a file's binders upwards (frs), so
# a def's keys are its own count below the count after it; a key past the
# end has no entry, and a set past it doubles the Array until it fits.
# The Array is one job's at a time and never shared, so a set or a lookup
# is one cell, in place
type Nw is Type:
  Nw{o: U32, d: Nat, n: U32, a: Array<Ne>}

# a set's answer: the entry it replaced, and the environment
type Sw is Type:
  Sw{old: Ne, m: Nw}

# a lookup's answer: the entry, and the environment
type Lk is Type:
  Lk{e: Nl, m: Nw}

# index i's key below o: o - i (mod 2^32, so one to one: the same entries
# answer the same lookups)
def nu.key(+o: U32, +i: U32) -> U32:
  (o - i : U32)

def nl.of(e: Ne) -> Nl:
  match e:
    case NeNo{}:
      NlNo{}
    case NeB{k, d}:
      NlB{k, d}
    case NeH{h}:
      NlH{h}
    case NeT{t}:
      NlT{t}

# cell i's entry x (w: the Array it left, and x) and the k cells after it
# moved into b
def nv.copy(k: Nat, w: Array<Ne> & Ne, b: Array<Ne>, +i: U32) -> Array<Ne>:
  match k:
    case 0n:
      (a, x) = w
      Array.set(Ne, b, i, x)
    case 1n+r:
      (a, x) = w
      nv.copy(r, Array.swap(Ne, a, (i + 1 : U32), NeNo{}), Array.set(Ne, b, i, x), (i + 1 : U32))

# the least d at or past this one whose 2^d passes j (32 at most)
def nv.dfor(fuel: Nat, +d: Nat, +n: U32, +j: U32) -> Nat:
  match fuel:
    case 0n:
      d
    case 1n+f:
      Bool.pick(Nat, U32.is_lt(j, n), d, nv.dfor(f, Nat.add(d, 1n), (n * 2 : U32), j))

def nv.grow.to(+d2: Nat, +o: U32, +n: U32, a: Array<Ne>) -> Nw:
  Nw{o, d2, (1 << d2 : U32), nv.copy(Nat.sub(U32.to_nat(n), 1n), Array.swap(Ne, a, 0, NeNo{}), Array.new(Ne, d2, NeNo{}), 0)}

# m with a cell for key j
def nv.grow(m: Nw, +j: U32) -> Nw:
  match m:
    case Nw{+o, +d, +n, a}:
      nv.grow.to(nv.dfor(32n, d, n, j), o, n, a)

def nv.sw.of(+o: U32, +d: Nat, +n: U32, w: Array<Ne> & Ne) -> Sw:
  (a, old) = w
  Sw{old, Nw{o, d, n, a}}

def nv.swap.in(m: Nw, +j: U32, x: Ne) -> Sw:
  match m:
    case Nw{o, d, n, a}:
      nv.sw.of(o, d, n, Array.swap(Ne, a, j, x))

def nv.swap.at(z: Bool, m: Nw, +j: U32, x: Ne) -> Sw:
  match z:
    case True{}:
      nv.swap.in(m, j, x)
    case False{}:
      nv.swap.in(nv.grow(m, j), j, x)

# m with index k bound to x, and what k was bound to (NeNo: nothing)
def nv.swap(m: Nw, +k: U32, x: Ne) -> Sw:
  match m:
    case Nw{+o, d, +n, a}:
      +j = nu.key(o, k)
      nv.swap.at(U32.is_lt(j, n), Nw{o, d, n, a}, j, x)

def nv.put.of(w: Sw) -> Nw:
  match w:
    case Sw{o, m}:
      m

# m with index k bound to x
def nv.put(m: Nw, +k: U32, x: Ne) -> Nw:
  nv.put.of(nv.swap(m, k, x))

def nv.lk.of(+o: U32, +d: Nat, +n: U32, w: Array<Ne> & Ne) -> Lk:
  (a, e) = w
  Lk{nl.of(e), Nw{o, d, n, a}}

def nv.look.in(m: Nw, +j: U32) -> Lk:
  match m:
    case Nw{o, d, n, a}:
      nv.lk.of(o, d, n, Array.get(Ne, a, j))

def nv.look.at(z: Bool, m: Nw, +j: U32) -> Lk:
  match z:
    case True{}:
      nv.look.in(m, j)
    case False{}:
      Lk{NlNo{}, m}

# index k's entry (em.get's), and m
def nv.look(m: Nw, +k: U32) -> Lk:
  match m:
    case Nw{+o, d, +n, a}:
      +j = nu.key(o, k)
      nv.look.at(U32.is_lt(j, n), Nw{o, d, n, a}, j)

# Templates
# ---------

# templates of a list of patterns, and the environment
type Tq is Type:
  Tq{xs: List<&2, Tp>, m: Nw}

type TJ is Type:
  TjPs{ps: List<&2, C.Pat>, m: Nw}
  TjVar{lk: Lk, k: String, i: U32, q: C.Q, u: C.Sp, t: List<&2, C.Pat>}
  TjCtr{k: String, u: C.Sp, r: Tq, t: List<&2, C.Pat>}
  TjCons{x: Tp, r: Tq}

# a pattern variable's entry: a share cell's is not read (nf.vj)
def tp.vj(cell: Bool, +i: U32, m: Nw) -> Lk:
  match cell:
    case True{}:
      Lk{NlNo{}, m}
    case False{}:
      nv.look(m, i)

def tp.go(+fuel: Nat, j: TJ) -> Tq:
  match fuel j:
    case 0n TjPs{ps, m}:
      Tq{Nil{}, m}
    case 0n TjVar{Lk{e, m}, k, i, q, u, t}:
      Tq{Nil{}, m}
    case 0n TjCtr{k, u, Tq{xs, m}, t}:
      Tq{Nil{}, m}
    case 0n TjCons{x, r}:
      r
    case 1n+p TjPs{ps, m}:
      match ps:
        case Nil{}:
          Tq{Nil{}, m}
        case Con{C.PVar{k, +i, q, u}, t}:
          tp.go(p, TjVar{tp.vj(U32.is_eq(i, C.MINUS()), i, m), k, i, q, u, t})
        case Con{C.PCtr{k, ys, u}, t}:
          tp.go(p, TjCtr{k, u, tp.go(p, TjPs{ys, m}), t})
    case 1n+p TjVar{Lk{e, m}, k, i, q, u, t}:
      tp.go(p, TjCons{TpVar{k, i, q, u, e}, tp.go(p, TjPs{t, m})})
    case 1n+p TjCtr{k, u, Tq{xs, m}, t}:
      tp.go(p, TjCons{TpCtr{k, xs, u}, tp.go(p, TjPs{t, m})})
    case 1n+p TjCons{x, Tq{xs, m}}:
      Tq{x <> xs, m}

def tp.first(xs: List<&2, Tp>) -> Tp:
  match xs:
    case Con{x, t}:
      x
    case Nil{}:
      TpCtr{"", Nil{}, C.NoSp{}}

# a Sub's pattern read in m
def tp.of(v: C.Pat, m: Nw) -> Tq:
  tp.go(4294967295n, TjPs{[v], m})

# a binder's Var as nf.go answers it: Var(k, d) adopting the occurrence's
# span (h.adopt), lowered (nf.h)
def nu.bv.at(z: Bool, k: String, +d: U32, s: C.Sp) -> HR:
  match z:
    case True{}:
      nf.h(h.adopt(HVar{k, d, C.NoSp{}}, s), d)
    case False{}:
      HRT{C.TVar{k, d, s}}

def nu.bv(k: String, +d: U32, s: C.Sp) -> HR:
  nu.bv.at(U32.is_eq(d, C.MINUS()), k, d, s)

type XJ is Data:
  XjT{t: Tp, s: C.Sp, d: U32}
  XjTs{ts: List<&2, Tp>, s: C.Sp, d: U32}
  XjV{cell: Bool, k: String, i: U32, s: C.Sp, e: Nl, d: U32}

# a template at an occurrence of span s, at depth d: nf.go's answer for
# the Sub's pattern as a term (patt.term(v, s)) in the Sub's environment
def tp.ex(+fuel: Nat, j: XJ) -> HR:
  match fuel j:
    case 0n _:
      HRE{C.ErRaw{"bendbis: term_higher ran out of fuel"}}
    case 1n+p XjTs{ts, +s, +d}:
      match ts:
        case Nil{}:
          HRTs{Nil{}}
        case Con{t, r}:
          nf.cons(tp.ex(p, XjT{t, s, d}), tp.ex(p, XjTs{r, s, d}))
    case 1n+p XjT{t, +s, +d}:
      match t:
        case TpCtr{k, xs, u}:
          nf.ks(tp.ex(p, XjTs{xs, s, d}), LCtr{k, C.sp.or(s, u)})
        case TpVar{k, +i, q, u, e}:
          tp.ex(p, XjV{U32.is_eq(i, C.MINUS()), k, i, C.sp.or(s, u), e, d})
    case 1n+p XjV{cell, k, i, +s, e, +d}:
      match cell:
        case True{}:
          HRT{C.TVar{k, i, s}}
        case False{}:
          match e:
            case NlNo{}:
              HRT{C.TRef{k, s, False{}}}
            case NlB{kb, db}:
              nu.bv(kb, db, s)
            case NlH{h}:
              nf.h(h.adopt(h, s), d)
            case NlT{t}:
              tp.ex(p, XjT{t, s, d})

# Back to the machine's environment (nf.slow)
# -------------------------------------------

# the patterns of templates
def tp.pats(xs: List<&2, Tp>) -> List<&2, C.Pat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{TpVar{k, i, q, u, e}, t}:
      C.PVar{k, i, q, u} <> tp.pats(t)
    case Con{TpCtr{k, ys, u}, t}:
      C.PCtr{k, tp.pats(ys), u} <> tp.pats(t)

def tp.pat1(ps: List<&2, C.Pat>) -> C.Pat:
  match ps:
    case Con{p, t}:
      p
    case Nil{}:
      C.PCtr{"", Nil{}, C.NoSp{}}

# the environment a template's pattern is read in: each variable's entry
# (a share cell's is never read), a template's as EvP{its pattern, its
# environment}
type Ej is Data:
  EjT{t: Tp}
  EjV{cell: Bool, i: U32, e: Nl}

def ej.ts(xs: List<&2, Tp>, r: List<&2, Ej>) -> List<&2, Ej>:
  match xs:
    case Nil{}:
      r
    case Con{x, t}:
      EjT{x} <> ej.ts(t, r)

def tp.em.go(+fuel: Nat, xs: List<&2, Ej>, acc: Em) -> Em:
  match fuel xs:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+f Con{EjT{TpCtr{k, ys, u}}, t}:
      tp.em.go(f, ej.ts(ys, t), acc)
    case 1n+f Con{EjT{TpVar{k, +i, q, u, e}}, t}:
      tp.em.go(f, EjV{U32.is_eq(i, C.MINUS()), i, e} <> t, acc)
    case 1n+f Con{EjV{True{}, i, e}, t}:
      tp.em.go(f, t, acc)
    case 1n+f Con{EjV{False{}, i, NlNo{}}, t}:
      tp.em.go(f, t, acc)
    case 1n+f Con{EjV{False{}, +i, NlB{kb, db}}, t}:
      tp.em.go(f, t, em.set(acc, i, EvH{HVar{kb, db, C.NoSp{}}}))
    case 1n+f Con{EjV{False{}, +i, NlH{h}}, t}:
      tp.em.go(f, t, em.set(acc, i, EvH{h}))
    case 1n+f Con{EjV{False{}, +i, NlT{+x}}, t}:
      tp.em.go(f, t, em.set(acc, i, EvP{tp.pat1(tp.pats([x])), tp.em.go(f, [EjT{x}], EmTip{})}))

def ev.of.nl(e: Nl) -> Ev:
  match e:
    case NlNo{}:
      EvNo{}
    case NlB{k, d}:
      EvH{HVar{k, d, C.NoSp{}}}
    case NlH{h}:
      EvH{h}
    case NlT{+x}:
      EvP{tp.pat1(tp.pats([x])), tp.em.go(4294967295n, [EjT{x}], EmTip{})}

# the machine's environment for the variables vs, and m
type Ce is Type:
  Ce{e: Em, m: Nw}

def nv.em.add(z: Bool, +j: U32, e: Nl, acc: Em) -> Em:
  match z e:
    case True{} _:
      acc
    case False{} NlNo{}:
      acc
    case False{} e:
      em.set(acc, j, ev.of.nl(e))

def nv.em.go(vs: List<&2, U32>, w: Lk, +j: U32, z: Bool, acc: Em) -> Ce:
  match vs w:
    case Nil{} Lk{e, m}:
      Ce{nv.em.add(z, j, e, acc), m}
    case Con{+i, r} Lk{e, m}:
      nv.em.go(r, nv.look(m, i), i, False{}, nv.em.add(z, j, e, acc))

# the machine on an App whose head may become a Lam (nf.aj's)
def nu.slow.of(+t: C.Tm, c: Ce, +d: U32) -> Nr:
  match c:
    case Ce{e, m}:
      Nr{nf.slow(t, e, d), m}

def nu.slow(+t: C.Tm, m: Nw, +d: U32) -> Nr:
  nu.slow.of(t, nv.em.go(tm.vars(t), Lk{NlNo{}, m}, 0, True{}, EmTip{}), d)

# A Let's bindings
# ----------------

# an entry a binder replaced, to put back
type Sv is Data:
  Sv{i: U32, old: Ne}

type NvL is Type:
  NvL{olds: List<&2, Sv>, m: Nw}

def nv.sv.add(z: Bool, +j: U32, o: Ne, acc: List<&2, Sv>) -> List<&2, Sv>:
  match z:
    case True{}:
      acc
    case False{}:
      Sv{j, o} <> acc

# a Let's bindings set as let.bind sets them (Var(k_j, d + j)), the
# entries they replaced newest first
def nv.lets.go(ms: List<&2, Bm>, +d: U32, w: Sw, +j: U32, z: Bool, acc: List<&2, Sv>) -> NvL:
  match ms w:
    case Nil{} Sw{o, m}:
      NvL{nv.sv.add(z, j, o, acc), m}
    case Con{Bm{k, +i, q}, r} Sw{o, m}:
      nv.lets.go(r, (d + 1 : U32), nv.swap(m, i, NeB{k, d}), i, False{}, nv.sv.add(z, j, o, acc))

def nv.unlets(olds: List<&2, Sv>, m: Nw) -> Nw:
  match olds:
    case Nil{}:
      m
    case Con{Sv{+i, o}, r}:
      nv.unlets(r, nv.put(m, i, o))

# The walk
# --------

type Nr is Type:
  Nr{r: HR, m: Nw}

type NU is Type:
  NuT{t: C.Tm, m: Nw, d: U32}
  NuTs{ts: List<&2, C.Tm>, m: Nw, d: U32}
  NuCons{a: Nr, ts: List<&2, C.Tm>, d: U32}
  NuCons2{a: HR, b: Nr}
  NuK1{a: Nr, sh: Lsh}
  NuK2{a: Nr, b: C.Tm, d: U32, sh: Lsh}
  NuK2b{a: HR, b: Nr, sh: Lsh}
  NuK3{a: Nr, b: C.Tm, c: C.Tm, d: U32, sh: Lsh}
  NuK3b{a: HR, b: Nr, c: C.Tm, d: U32, sh: Lsh}
  NuK3c{a: HR, b: HR, c: Nr, sh: Lsh}
  NuKs{a: Nr, sh: Lsh}
  NuAll{a: Nr, k: String, i: U32, B: C.Tm, d: U32, sh: Lsh}
  NuSw{w: Sw, t: C.Tm, d: U32, i: U32}
  NuRst{a: Nr, i: U32, old: Ne}
  NuSub{q: Tq, i: U32, f: C.Tm, d: U32}
  NuVar{cell: Bool, lk: Lk, k: String, i: U32, s: C.Sp, d: U32}
  NuApp{z: Bool, f: C.Tm, x: C.Tm, s: C.Sp, m: Nw, d: U32}
  NuLet{a: Nr, ms: List<&2, Bm>, f: C.Tm, d: U32, s: C.Sp}
  NuLb{l: NvL, f: C.Tm, d: U32}
  NuUnl{a: Nr, olds: List<&2, Sv>}
  NuLet2{v: HR, b: Nr, ms: List<&2, Bm>, d: U32, s: C.Sp}

def nr.drop(+msg: String, j: NU) -> Nr:
  Nr{HRE{C.ErRaw{msg}}, Nw{0, 0n, 1, Array.new(Ne, 0n, NeNo{})}}

def nu.go(+fuel: Nat, j: NU) -> Nr:
  match fuel j:
    case 0n j:
      nr.drop("bendbis: term_higher ran out of fuel", j)
    case 1n+p NuTs{ts, m, +d}:
      match ts:
        case Nil{}:
          Nr{HRTs{Nil{}}, m}
        case Con{t, r}:
          nu.go(p, NuCons{nu.go(p, NuT{t, m, d}), r, d})
    case 1n+p NuCons{Nr{a, m}, r, +d}:
      nu.go(p, NuCons2{a, nu.go(p, NuTs{r, m, d})})
    case 1n+p NuCons2{a, Nr{b, m}}:
      Nr{nf.cons(a, b), m}
    case 1n+p NuK1{Nr{a, m}, sh}:
      Nr{nf.k1(a, sh), m}
    case 1n+p NuK2{Nr{a, m}, b, +d, sh}:
      nu.go(p, NuK2b{a, nu.go(p, NuT{b, m, d}), sh})
    case 1n+p NuK2b{a, Nr{b, m}, sh}:
      Nr{nf.k2(a, b, sh), m}
    case 1n+p NuK3{Nr{a, m}, b, c, +d, sh}:
      nu.go(p, NuK3b{a, nu.go(p, NuT{b, m, d}), c, d, sh})
    case 1n+p NuK3b{a, Nr{b, m}, c, +d, sh}:
      nu.go(p, NuK3c{a, b, nu.go(p, NuT{c, m, d}), sh})
    case 1n+p NuK3c{a, b, Nr{c, m}, sh}:
      Nr{nf.k3(a, b, c, sh), m}
    case 1n+p NuKs{Nr{a, m}, sh}:
      Nr{nf.ks(a, sh), m}
    case 1n+p NuAll{Nr{a, m}, +k, +i, B, +d, sh}:
      nu.go(p, NuK2b{a, nu.go(p, NuSw{nv.swap(m, i, NeB{k, d}), B, (d + 1 : U32), i}), sh})
    case 1n+p NuSw{Sw{old, m}, t, +d, +i}:
      nu.go(p, NuRst{nu.go(p, NuT{t, m, d}), i, old})
    case 1n+p NuRst{Nr{a, m}, +i, old}:
      Nr{a, nv.put(m, i, old)}
    case 1n+p NuSub{Tq{xs, m}, +i, f, +d}:
      nu.go(p, NuSw{nv.swap(m, i, NeT{tp.first(xs)}), f, d, i})
    case 1n+p NuVar{True{}, Lk{e, m}, k, i, s, d}:
      Nr{HRT{C.TVar{k, i, s}}, m}
    case 1n+p NuVar{False{}, Lk{NlNo{}, m}, k, i, s, d}:
      Nr{HRT{C.TRef{k, s, False{}}}, m}
    case 1n+p NuVar{False{}, Lk{NlB{kb, db}, m}, k, i, s, d}:
      Nr{nu.bv(kb, db, s), m}
    case 1n+p NuVar{False{}, Lk{NlH{h}, m}, k, i, +s, +d}:
      Nr{nf.h(h.adopt(h, s), d), m}
    case 1n+p NuVar{False{}, Lk{NlT{t}, m}, k, i, +s, +d}:
      Nr{tp.ex(4294967295n, XjT{t, s, d}), m}
    case 1n+p NuApp{z, f, x, s, m, +d}:
      match z:
        case True{}:
          nu.slow(C.TApp{f, x, s}, m, d)
        case False{}:
          nu.go(p, NuK2{nu.go(p, NuT{f, m, d}), x, d, LApp{s}})
    case 1n+p NuLet{Nr{v, m}, +ms, f, +d, s}:
      +n = U32.from_nat(List.length(&2, Bm, ms))
      nu.go(p, NuLet2{v, nu.go(p, NuLb{nv.lets.go(ms, d, Sw{NeNo{}, m}, 0, True{}, Nil{}), f, (d + n : U32)}), ms, d, s})
    case 1n+p NuLb{NvL{olds, m}, f, +d}:
      nu.go(p, NuUnl{nu.go(p, NuT{f, m, d}), olds})
    case 1n+p NuUnl{Nr{a, m}, olds}:
      Nr{a, nv.unlets(olds, m)}
    case 1n+p NuLet2{v, Nr{b, m}, ms, +d, s}:
      Nr{nf.let(v, b, ms, d, s), m}
    case 1n+p NuT{t, m, +d}:
      match t:
        case C.TVar{k, +i, s}:
          +cell = U32.is_eq(i, C.MINUS())
          nu.go(p, NuVar{cell, tp.vj(cell, i, m), k, i, s, d})
        case C.TVr{k, i, s, r}:
          Nr{HRT{C.TRef{r, s, False{}}}, m}
        case C.TRef{+k, s, b}:
          Nr{nf.ref(is_op(k), k, s, b), m}
        case C.TSub{+i, v, f, s}:
          nu.go(p, NuSub{tp.of(v, m), i, f, d})
        case C.TLet{+bs, f, s}:
          nu.go(p, NuLet{nu.go(p, NuTs{bnd.vals(bs), m, d}), bnd.metas(bs), f, d, s})
        case C.TTyp{g, s}:
          nu.go(p, NuK1{nu.go(p, NuT{g, m, d}), LTyp{s}})
        case C.TQnt{s}:
          Nr{HRT{C.TQnt{s}}, m}
        case C.TQua{q, s}:
          Nr{HRT{C.TQua{q, s}}, m}
        case C.TMin{a, b, s}:
          nu.go(p, NuK2{nu.go(p, NuT{a, m, d}), b, d, LMin{s}})
        case C.TAll{q, +k, +i, A, B, s}:
          nu.go(p, NuAll{nu.go(p, NuT{A, m, d}), k, i, B, d, LAll{q, k, d, s}})
        case C.TLam{+k, +i, f, s, q}:
          nu.go(p, NuK1{nu.go(p, NuSw{nv.swap(m, i, NeB{k, d}), f, (d + 1 : U32), i}), LLam{k, d, s, q}})
        case C.TApp{+f, x, s}:
          nu.go(p, NuApp{may.lam(f), f, x, s, m, d})
        case C.TAdt{k, xs, r, s}:
          nu.go(p, NuKs{nu.go(p, NuTs{xs, m, d}), LAdt{k, r, s}})
        case C.TCtr{k, xs, s}:
          nu.go(p, NuKs{nu.go(p, NuTs{xs, m, d}), LCtr{k, s}})
        case C.TNat{v, s}:
          Nr{HRT{C.TNat{v, s}}, m}
        case C.TU32{v, s}:
          Nr{HRT{C.TU32{v, s}}, m}
        case C.TF32{v, s}:
          Nr{HRT{C.TF32{v, s}}, m}
        case C.TStr{v, s}:
          Nr{HRT{C.TStr{v, s}}, m}
        case C.TMat{k, h, g, s}:
          nu.go(p, NuK2{nu.go(p, NuT{h, m, d}), g, d, LMat{k, s}})
        case C.TEfq{s}:
          Nr{HRT{C.TEfq{s}}, m}
        case C.TEql{a, b, A, s}:
          nu.go(p, NuK3{nu.go(p, NuT{a, m, d}), b, A, d, LEql{s}})
        case C.TRfl{s}:
          Nr{HRT{C.TRfl{s}}, m}
        case C.TRwt{e, g, f, s}:
          nu.go(p, NuK3{nu.go(p, NuT{e, m, d}), g, f, d, LRwt{s}})
        case C.THol{k, s}:
          Nr{HRT{C.THol{k, s}}, m}
        case C.TAnn{x, A, s}:
          nu.go(p, NuK2{nu.go(p, NuT{x, m, d}), A, d, LAnn{s}})

def nr.r(r: Nr) -> HR:
  match r:
    case Nr{h, m}:
      h

# nf(t), its environment keyed below top (any top past t's indices: the
# keys are one to one, and the Array holds them; the parser gives its
# binder count after the def, P.norm.by)
def nf.at(t: C.Tm, +top: U32) -> HR:
  nr.r(nu.go(4294967295n, NuT{t, Nw{(top - 1 : U32), 6n, 64, Array.new(Ne, 6n, NeNo{})}, 0}))

# one past the greatest index t binds or reads (a share cell's aside)
def ix.max(+i: U32, +acc: U32) -> U32:
  Bool.pick(U32, Bool.or(U32.is_eq(i, C.MINUS()), U32.is_lt(i, acc)), acc, (i + 1 : U32))

def ix.pats(ps: List<&2, C.Pat>, +acc: U32) -> U32:
  match ps:
    case Nil{}:
      acc
    case Con{C.PVar{k, +i, q, s}, r}:
      ix.pats(r, ix.max(i, acc))
    case Con{C.PCtr{k, xs, s}, r}:
      ix.pats(r, ix.pats(xs, acc))

def ix.bnds(bs: List<&2, C.Bnd>, +acc: U32) -> U32:
  match bs:
    case Nil{}:
      acc
    case Con{C.Bnd{k, +i, q, v}, t}:
      ix.bnds(t, ix.max(i, acc))

def ix.top.go(+fuel: Nat, js: List<&2, C.Tm>, +acc: U32) -> U32:
  match fuel js:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+f Con{t, r}:
      match t:
        case C.TVar{k, +i, s}:
          ix.top.go(f, r, ix.max(i, acc))
        case C.TVr{k, +i, s, q}:
          ix.top.go(f, r, ix.max(i, acc))
        case C.TSub{+i, v, g, s}:
          ix.top.go(f, g <> r, ix.pats([v], ix.max(i, acc)))
        case C.TLet{+bs, g, s}:
          ix.top.go(f, List.append(&2, C.Tm, bnd.vals(bs), g <> r), ix.bnds(bs, acc))
        case C.TTyp{g, s}:
          ix.top.go(f, g <> r, acc)
        case C.TMin{a, b, s}:
          ix.top.go(f, a <> b <> r, acc)
        case C.TAll{q, k, +i, A, B, s}:
          ix.top.go(f, A <> B <> r, ix.max(i, acc))
        case C.TLam{k, +i, g, s, q}:
          ix.top.go(f, g <> r, ix.max(i, acc))
        case C.TApp{g, x, s}:
          ix.top.go(f, g <> x <> r, acc)
        case C.TAdt{k, xs, rs, s}:
          ix.top.go(f, List.append(&2, C.Tm, xs, r), acc)
        case C.TCtr{k, xs, s}:
          ix.top.go(f, List.append(&2, C.Tm, xs, r), acc)
        case C.TMat{k, h, m, s}:
          ix.top.go(f, h <> m <> r, acc)
        case C.TEql{a, b, T, s}:
          ix.top.go(f, a <> b <> T <> r, acc)
        case C.TRwt{e, p, g, s}:
          ix.top.go(f, e <> p <> g <> r, acc)
        case C.TAnn{x, T, s}:
          ix.top.go(f, x <> T <> r, acc)
        case t:
          ix.top.go(f, r, acc)

def nf(+t: C.Tm) -> HR:
  nf.at(t, ix.top.go(4294967295n, [t], 0))

# whether a def body names a bare operator (a Ref is_op holds of) anywhere
# (then P.norm.by takes the machine, whose error, the first operator in its
# order, is the answer): a work list, on fuel; out of fuel, yes
type OpW is Data:
  OwT{t: C.Tm}
  OwB{b: C.Body}

def ow.ts(ts: List<&2, C.Tm>, r: List<&2, OpW>) -> List<&2, OpW>:
  match ts:
    case Nil{}:
      r
    case Con{t, u}:
      OwT{t} <> ow.ts(u, r)

def ow.rows(rs: List<&2, C.Row>, r: List<&2, OpW>) -> List<&2, OpW>:
  match rs:
    case Nil{}:
      r
    case Con{C.Row{ps, f}, u}:
      OwB{f} <> ow.rows(u, r)

def ow.bnds(bs: List<&2, C.Bnd>, r: List<&2, OpW>) -> List<&2, OpW>:
  match bs:
    case Nil{}:
      r
    case Con{C.Bnd{k, i, q, v}, u}:
      OwT{v} <> ow.bnds(u, r)

def ops.go(fuel: Nat, ws: List<&2, OpW>) -> Bool:
  match fuel ws:
    case 0n _:
      True{}
    case _ Nil{}:
      False{}
    case 1n+f Con{OwB{b}, r}:
      match b:
        case C.BMat{es, rs, s}:
          ops.go(f, ow.ts(es, ow.rows(rs, r)))
        case C.BLoc{ks, q, vs, g}:
          ops.go(f, ow.ts(vs, OwB{g} <> r))
        case C.BTm{t}:
          ops.go(f, OwT{t} <> r)
    case 1n+f Con{OwT{t}, r}:
      match t:
        case C.TRef{k, s, b}:
          Bool.or(is_op(k), ops.go(f, r))
        case C.TSub{i, v, g, s}:
          ops.go(f, OwT{g} <> r)
        case C.TLet{bs, g, s}:
          ops.go(f, ow.bnds(bs, OwT{g} <> r))
        case C.TTyp{g, s}:
          ops.go(f, OwT{g} <> r)
        case C.TMin{a, b, s}:
          ops.go(f, OwT{a} <> OwT{b} <> r)
        case C.TAll{q, k, i, A, B, s}:
          ops.go(f, OwT{A} <> OwT{B} <> r)
        case C.TLam{k, i, g, s, q}:
          ops.go(f, OwT{g} <> r)
        case C.TApp{a, b, s}:
          ops.go(f, OwT{a} <> OwT{b} <> r)
        case C.TAdt{k, xs, rr, s}:
          ops.go(f, ow.ts(xs, r))
        case C.TCtr{k, xs, s}:
          ops.go(f, ow.ts(xs, r))
        case C.TMat{k, h, m, s}:
          ops.go(f, OwT{h} <> OwT{m} <> r)
        case C.TEql{a, b, A, s}:
          ops.go(f, OwT{a} <> OwT{b} <> OwT{A} <> r)
        case C.TRwt{e, m, g, s}:
          ops.go(f, OwT{e} <> OwT{m} <> OwT{g} <> r)
        case C.TAnn{x, A, s}:
          ops.go(f, OwT{x} <> OwT{A} <> r)
        case _:
          ops.go(f, r)

def body.ops(b: C.Body) -> Bool:
  ops.go(4294967295n, [OwB{b}])

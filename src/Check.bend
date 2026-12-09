import Base
import ./Core.bend as C
import ./Text.bend as T
import ./High.bend as H
import ./Show.bend as S
import ./Wnf.bend as W

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Check: bend.ts's checker: term_infer, term_check, tele_check,
# term_check_kind, uses_close, term_descend, book_adt, ctx_dead, def_check
# and def_inst, as one recursive def, ck.go, on the fuel's predecessor (a
# rule's premises are its jobs, KJ; its rest after a premise is a frame,
# a KJ too, on that premise's answer: no closure, see "The jobs"), in the
# checker's monad K unrolled: a run on the checker's state (the book as it
# grows: its defs, the template instances minted so far; the names the def
# being checked refers to; a counter) to a value or the Err bend.ts would
# throw.
#
# A checked term returns, in bend.ts, as an elaborated LTerm (each node
# Ann-wrapped with its type); bendbis keeps of it what is read later: the
# usage, its head (check-any's note), and the names it refers to, which
# book_promises floods (the state's rs, a node's own name and the
# first-order part of its type, as term_refs walks it). A premise whose
# term bend.ts drops (infer-ann's type, a binder's kind check at a lambda
# or a let, def_inst's ~ arguments) is checked quietly: its names do not
# count. term_check_kind's err.exp === kind is a tag here: the kind's id
# rides with the expected type (g) down every rule that passes it on.

# Contexts and usages: bend.ts's PMaps (key 0 here, an odd key k left as
# (k-1)/2, an even one right as (k-2)/2)
# ----------------------------------------------------------------------

type An is Data:
  An{q: C.Q, k: String, T: H.H}

type Cx is Data:
  CxTip{}
  CxBin{v: Maybe<&2, An>, l: Cx, r: Cx}

def cx.get.go(fuel: Nat, m: Cx, side: Nat, +k: U32) -> Maybe<&2, An>:
  match fuel m:
    case 0n _:
      None{}
    case _ CxTip{}:
      None{}
    case 1n+f CxBin{v, l, r}:
      match side:
        case 0n:
          v
        case 1n:
          +j = H.em.down(k, 1n)
          cx.get.go(f, l, H.em.side(j), j)
        case _:
          +j = H.em.down(k, 2n)
          cx.get.go(f, r, H.em.side(j), j)

def cx.get(m: Cx, +k: U32) -> Maybe<&2, An>:
  cx.get.go(H.em.fuel(), m, H.em.side(k), k)

def cx.set.go(fuel: Nat, m: Cx, side: Nat, +k: U32, x: An) -> Cx:
  match fuel m:
    case 0n m:
      m
    case 1n+f CxTip{}:
      match side:
        case 0n:
          CxBin{Some{x}, CxTip{}, CxTip{}}
        case 1n:
          +j = H.em.down(k, 1n)
          CxBin{None{}, cx.set.go(f, CxTip{}, H.em.side(j), j, x), CxTip{}}
        case _:
          +j = H.em.down(k, 2n)
          CxBin{None{}, CxTip{}, cx.set.go(f, CxTip{}, H.em.side(j), j, x)}
    case 1n+f CxBin{v, l, r}:
      match side:
        case 0n:
          CxBin{Some{x}, l, r}
        case 1n:
          +j = H.em.down(k, 1n)
          CxBin{v, cx.set.go(f, l, H.em.side(j), j, x), r}
        case _:
          +j = H.em.down(k, 2n)
          CxBin{v, l, cx.set.go(f, r, H.em.side(j), j, x)}

# ctx_bind
def cx.set(m: Cx, +k: U32, x: An) -> Cx:
  cx.set.go(H.em.fuel(), m, H.em.side(k), k, x)

# an entry and its index
type Ci is Data:
  Ci{i: U32, a: An}

def cx.items.v(v: Maybe<&2, An>, +i: U32, rest: List<&2, Ci>) -> List<&2, Ci>:
  match v:
    case None{}:
      rest
    case Some{a}:
      Ci{i, a} <> rest

# pmap_to_array: here, then the left keys, then the right ones
def cx.items(m: Cx, +acc: U32, +scl: U32) -> List<&2, Ci>:
  match m:
    case CxTip{}:
      Nil{}
    case CxBin{v, l, r}:
      +s2 = (scl * 2 : U32)
      cx.items.v(v, acc, List.append(&2, Ci, cx.items(l, (acc + scl : U32), s2), cx.items(r, (acc + s2 : U32), s2)))

# whether x goes before xs's head (ci.ins.go's choice, read before it: no
# closure for the rest, so the checker stays fork-free, DESIGN.md R3)
def ci.lt(x: Ci, xs: List<&2, Ci>) -> Bool:
  match x xs:
    case Ci{+i, a} Con{Ci{+j, b}, t}:
      U32.is_lt(i, j)
    case _ _:
      True{}

def ci.ins.go(xs: List<&2, Ci>, z: Bool, +x: Ci) -> List<&2, Ci>:
  match xs z:
    case Nil{} _:
      [x]
    case Con{y, t} True{}:
      x <> y <> t
    case Con{y, +t} False{}:
      y <> ci.ins.go(t, ci.lt(x, t), x)

def ci.ins(+x: Ci, +xs: List<&2, Ci>) -> List<&2, Ci>:
  ci.ins.go(xs, ci.lt(x, xs), x)

def ci.sort(xs: List<&2, Ci>) -> List<&2, Ci>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      ci.ins(x, ci.sort(t))

# the entries by index
def cx.sorted(m: Cx) -> List<&2, Ci>:
  ci.sort(cx.items(m, 0, 1))

def ci.max(xs: List<&2, Ci>, +n: U32) -> U32:
  match xs:
    case Nil{}:
      n
    case Con{Ci{+i, a}, t}:
      ci.max(t, U32.max(n, (i + 1 : U32)))

def ci.name(xs: List<&2, Ci>, +i: U32) -> String:
  match xs:
    case Nil{}:
      "_"
    case Con{Ci{+j, An{q, k, A}}, t}:
      Bool.pick(String, U32.is_eq(i, j), k, ci.name(t, i))

def scope.go(n: Nat, +xs: List<&2, Ci>, +i: U32) -> List<&2, String>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      ci.name(xs, i) <> scope.go(m, xs, (i + 1 : U32))

# ctx_scope: each index's name, "_" for an index with none
def cx.scope(m: Cx) -> List<&2, String>:
  +xs = cx.items(m, 0, 1)
  scope.go(U32.to_nat(ci.max(xs, 0)), xs, 0)

def cx.pre.go(fuel: Nat, ms: List<&2, Cx>) -> List<&2, An>:
  match fuel ms:
    case 0n _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case 1n+f Con{CxTip{}, t}:
      cx.pre.go(f, t)
    case 1n+f Con{CxBin{None{}, l, r}, t}:
      cx.pre.go(f, l <> r <> t)
    case 1n+f Con{CxBin{Some{a}, l, r}, t}:
      a <> cx.pre.go(f, l <> r <> t)

# pmap_any's order: here, then the left, then the right
def cx.pre(m: Cx) -> List<&2, An>:
  cx.pre.go(4294967295n, [m])

type Us is Data:
  UsTip{}
  UsBin{v: Maybe<&2, C.Q>, l: Us, r: Us}

def us.get.go(fuel: Nat, m: Us, side: Nat, +k: U32) -> Maybe<&2, C.Q>:
  match fuel m:
    case 0n _:
      None{}
    case _ UsTip{}:
      None{}
    case 1n+f UsBin{v, l, r}:
      match side:
        case 0n:
          v
        case 1n:
          +j = H.em.down(k, 1n)
          us.get.go(f, l, H.em.side(j), j)
        case _:
          +j = H.em.down(k, 2n)
          us.get.go(f, r, H.em.side(j), j)

def us.get(m: Us, +k: U32) -> Maybe<&2, C.Q>:
  us.get.go(H.em.fuel(), m, H.em.side(k), k)

def us.set.go(fuel: Nat, m: Us, side: Nat, +k: U32, x: C.Q) -> Us:
  match fuel m:
    case 0n m:
      m
    case 1n+f UsTip{}:
      match side:
        case 0n:
          UsBin{Some{x}, UsTip{}, UsTip{}}
        case 1n:
          +j = H.em.down(k, 1n)
          UsBin{None{}, us.set.go(f, UsTip{}, H.em.side(j), j, x), UsTip{}}
        case _:
          +j = H.em.down(k, 2n)
          UsBin{None{}, UsTip{}, us.set.go(f, UsTip{}, H.em.side(j), j, x)}
    case 1n+f UsBin{v, l, r}:
      match side:
        case 0n:
          UsBin{Some{x}, l, r}
        case 1n:
          +j = H.em.down(k, 1n)
          UsBin{v, us.set.go(f, l, H.em.side(j), j, x), r}
        case _:
          +j = H.em.down(k, 2n)
          UsBin{v, l, us.set.go(f, r, H.em.side(j), j, x)}

def us.set(m: Us, +k: U32, x: C.Q) -> Us:
  us.set.go(H.em.fuel(), m, H.em.side(k), k, x)

def q.merge(a: Maybe<&2, C.Q>, b: Maybe<&2, C.Q>, add: Bool) -> Maybe<&2, C.Q>:
  match a b:
    case None{} b:
      b
    case a None{}:
      a
    case Some{+x} Some{+y}:
      Some{Bool.pick(C.Q, add, C.q.add(x, y), C.q.join(x, y))}

# pmap_union, by quant_add (add) or quant_join
def us.union(a: Us, b: Us, +add: Bool) -> Us:
  match a b:
    case UsTip{} b:
      b
    case a UsTip{}:
      a
    case UsBin{v1, l1, r1} UsBin{v2, l2, r2}:
      UsBin{q.merge(v1, v2, add), us.union(l1, l2, add), us.union(r1, r2, add)}

def us.add(a: Us, b: Us) -> Us:
  us.union(a, b, True{})

def us.join(a: Us, b: Us) -> Us:
  us.union(a, b, False{})

def us.one(+k: U32, q: C.Q) -> Us:
  us.set(UsTip{}, k, q)

# The checker's values and state
# ------------------------------

# the elaborated term's head, as check-any's note reads it
# (term_strip(term_unapply(term_strip(tm))[0])): a Ref, an App of one
type Es is Data:
  EsNo{}
  EsRef{k: String}
  EsApp{k: String}

def es.app(e: Es) -> Es:
  match e:
    case EsRef{k}:
      EsApp{k}
    case _:
      EsNo{}

def es.name(e: Es) -> Maybe<&2, String>:
  match e:
    case EsRef{k}:
      Some{k}
    case EsApp{k}:
      Some{k}
    case EsNo{}:
      None{}

# what a job answers: an Infer (its type, usage, pending ~ arguments, head),
# a Check, a telescope's usage and rest, a term, an instance's name, a
# datatype's view (book_adt), a truth, or nothing
type KV is Data:
  VI{ty: H.H, us: Us, x: U32, es: Es, t: C.Tm}
  VU{us: Us, es: Es, t: C.Tm}
  VT{us: Us, ret: H.H, xs: List<&2, C.Tm>}
  VH{h: H.H}
  VS{us: Us}
  VK{k: String}
  VA{n: U32, T: H.H, c: List<&2, W.Cr>}
  VB{b: Bool}
  VN{}
  # a cold job ck.go handed back unrun, and the jobs that wait on its
  # answer, innermost first (ck.run runs them; DESIGN.md R3)
  VCold{j: KJ, ks: List<&2, KJ>}

def kv.ty(v: KV) -> H.H:
  match v:
    case VI{ty, us, x, es, t}:
      ty
    case _:
      H.HHol{"bendbis: kv.ty", C.NoSp{}}

def kv.us(v: KV) -> Us:
  match v:
    case VI{ty, us, x, es, t}:
      us
    case VU{us, es, t}:
      us
    case VT{us, ret, xs}:
      us
    case _:
      UsTip{}

def kv.x(v: KV) -> U32:
  match v:
    case VI{ty, us, x, es, t}:
      x
    case _:
      0

def kv.es(v: KV) -> Es:
  match v:
    case VI{ty, us, x, es, t}:
      es
    case VU{us, es, t}:
      es
    case _:
      EsNo{}

def kv.ret(v: KV) -> H.H:
  match v:
    case VT{us, ret, xs}:
      ret
    case VH{h}:
      h
    case _:
      H.HHol{"bendbis: kv.ret", C.NoSp{}}

def kv.n(v: KV) -> U32:
  match v:
    case VA{n, T, c}:
      n
    case _:
      0

def kv.T(v: KV) -> H.H:
  match v:
    case VA{n, T, c}:
      T
    case _:
      H.HHol{"bendbis: kv.T", C.NoSp{}}

def kv.c(v: KV) -> List<&2, W.Cr>:
  match v:
    case VA{n, T, c}:
      c
    case _:
      Nil{}

def kv.b(v: KV) -> Bool:
  match v:
    case VB{b}:
      b
    case _:
      False{}

def kv.k(v: KV) -> String:
  match v:
    case VK{k}:
      k
    case _:
      ""

# the def's own equation (bend.ts's LHS): its call rebuilt as the tree
# walks, the parameters left, its name, its parameter quantities, @unsafe,
# and the instance depth
type Lhs is Data:
  Lhs{t: H.H, n: U32, dn: String, qs: List<&2, C.Q>, u: Bool, z: U32}

def lhs.t(l: Lhs) -> H.H:
  match l:
    case Lhs{t, n, dn, qs, u, z}:
      t

def lhs.n(l: Lhs) -> U32:
  match l:
    case Lhs{t, n, dn, qs, u, z}:
      n

def lhs.dn(l: Lhs) -> String:
  match l:
    case Lhs{t, n, dn, qs, u, z}:
      dn

def lhs.qs(l: Lhs) -> List<&2, C.Q>:
  match l:
    case Lhs{t, n, dn, qs, u, z}:
      qs

def lhs.u(l: Lhs) -> Bool:
  match l:
    case Lhs{t, n, dn, qs, u, z}:
      u

def lhs.z(l: Lhs) -> U32:
  match l:
    case Lhs{t, n, dn, qs, u, z}:
      z

# lhs_kind: an @unsafe def's + binder needs no Data
def lhs.kind(l: Lhs, q: C.Q) -> C.Q:
  match q:
    case C.QM{}:
      Bool.pick(C.Q, lhs.u(l), C.QL{}, C.QM{})
    case q:
      q

def lhs.step.go(z: Bool, l: Lhs, x: H.H) -> Lhs:
  match z l:
    case True{} Lhs{t, +n, dn, qs, u, zz}:
      Lhs{W.ap(t, x, C.NoSp{}), (n - 1 : U32), dn, qs, u, zz}
    case False{} l:
      l

# check-lam: the lhs takes x while a parameter remains
def lhs.step(+l: Lhs, x: H.H) -> Lhs:
  lhs.step.go(U32.is_gt(lhs.n(l), 0), l, x)

def lhs.ext.go(z: Bool, l: Lhs, +k: String, +n: U32) -> Lhs:
  match z l:
    case True{} Lhs{t, +m, dn, qs, u, zz}:
      Lhs{W.lhs_ext(t, k, n), ((m - 1 : U32) + n : U32), dn, qs, u, zz}
    case False{} l:
      l

# check-mat: a case's lhs rebuilds the column from its n fields
def lhs.ext(+l: Lhs, k: String, n: U32) -> Lhs:
  lhs.ext.go(U32.is_gt(lhs.n(l), 0), l, k, n)

# what an error shows: a text, or a term
type Ex is Data:
  ExS{s: String}
  ExH{h: H.H}

# bend.ts's Err: the book it was thrown in, its context, expected and
# observed, span, def and note; g the expected kind's tag (0: none)
type Ek is Data:
  Ek{bk: Map<&2, W.Td>, ctx: Cx, exp: Ex, obs: Maybe<&2, Ex>, spn: C.Sp, dn: Maybe<&2, String>, nte: Maybe<&2, String>, g: U32}

# a file a span can point into: its id, text and names
type Fi is Data:
  Fi{fid: U32, txt: List<&2, U32>, fl: S.Fl}

def fi.fl(fs: List<&2, Fi>, +f: U32) -> S.Fl:
  match fs:
    case Nil{}:
      S.NoFl{}
    case Con{Fi{+g, txt, fl}, t}:
      Bool.pick(S.Fl, U32.is_eq(f, g), fl, fi.fl(t, f))

def fi.txt(fs: List<&2, Fi>, +f: U32) -> List<&2, U32>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fi{+g, txt, fl}, t}:
      Bool.pick(List<&2, U32>, U32.is_eq(f, g), txt, fi.txt(t, f))

def sp.fl(fs: List<&2, Fi>, s: C.Sp) -> S.Fl:
  match s:
    case C.NoSp{}:
      S.NoFl{}
    case C.Sp{f, b, e}:
      fi.fl(fs, f)

# the checker's state: the book's defs and datatypes (tlds), constructors,
# each template's instances (term_key to name), the names the def being
# checked refers to, the kind tag counter, the files, and the TODO count
type Ks is Data:
  Ks{tl: Map<&2, W.Td>, ct: Map<&2, W.Cr>, tp: Map<&2, Map<&2, String>>, rs: Map<&2, Bool>, g: U32, fs: List<&2, Fi>, hols: U32, el: W.El}

type KR<-A: Type> is Type:
  KOk{v: A, st: Ks}
  KErr{e: Ek}

def K(-A: Type) -> Type:
  Ks -> KR<A>

def K.pure(-A: Type, x: A) -> K(A):
  st => KOk{x, st}

def K.bind.go(-A: Type, -B: Type, r: KR<A>, f: A -> K(B)) -> KR<B>:
  match r:
    case KOk{a, st}:
      f(a, st)
    case KErr{e}:
      KErr{e}

def K.bind(-A: Type, -B: Type, m: K(A), f: A -> K(B)) -> K(B):
  st => K.bind.go(A, B, m(st), f)

def K.throw(-A: Type, e: Ek) -> K(A):
  st => KErr{e}

def K.if(-A: Type, z: Bool, a: K(A), b: K(A)) -> K(A):
  match z:
    case True{}:
      a
    case False{}:
      b

def ks.tl(st: Ks) -> Map<&2, W.Td>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      tl

def ks.fs(st: Ks) -> List<&2, Fi>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      fs

# Err(book, ctx, exp, obs, spn, def, nte), g the expected kind's tag
def K.err(-A: Type, ctx: Cx, exp: Ex, obs: Maybe<&2, Ex>, spn: C.Sp, dn: Maybe<&2, String>, nte: Maybe<&2, String>, g: U32) -> K(A):
  st => KErr{Ek{ks.tl(st), ctx, exp, obs, spn, dn, nte, g}}

def K.raw(-A: Type, m: String) -> K(A):
  st => K.err(A, CxTip{}, ExS{m}, None{}, C.NoSp{}, None{}, None{}, 0, st)

# try { m } catch (e) { h(e) }: an error is final in bend.ts's checker
# but where a rule rewrites it and throws it again
def K.catch.go(r: KR<KV>, h: Ek -> K(KV), st: Ks) -> KR<KV>:
  match r:
    case KOk{v, s2}:
      KOk{v, s2}
    case KErr{e}:
      h(e, st)

def K.catch(m: K(KV), h: Ek -> K(KV)) -> K(KV):
  +st => K.catch.go(m(st), h, st)

# a step that does nothing (a do block opening with a let needs one first)
def K.nop() -> K(Unit):
  st => KOk{Unit{}, st}

def K.st() -> K(Ks):
  +st => KOk{st, st}

def K.tl.go(st: Ks) -> KR<Map<&2, W.Td>>:
  match st:
    case Ks{+tl, ct, tp, rs, g, fs, hols, el}:
      KOk{tl, Ks{tl, ct, tp, rs, g, fs, hols, el}}

def K.tl() -> K(Map<&2, W.Td>):
  st => K.tl.go(st)

# the book as the world wnf reads (K.tl's map, both sides), read in one step
def K.w.go(st: Ks) -> KR<W.W>:
  match st:
    case Ks{+tl, ct, tp, rs, g, fs, hols, el}:
      KOk{W.W{tl, tl, False{}}, Ks{tl, ct, tp, rs, g, fs, hols, el}}

def K.w() -> K(W.W):
  st => K.w.go(st)

def K.ct.go(st: Ks) -> KR<Map<&2, W.Cr>>:
  match st:
    case Ks{tl, +ct, tp, rs, g, fs, hols, el}:
      KOk{ct, Ks{tl, ct, tp, rs, g, fs, hols, el}}

def K.ct() -> K(Map<&2, W.Cr>):
  st => K.ct.go(st)

def K.fl.go(s: C.Sp, st: Ks) -> KR<S.Fl>:
  match st:
    case Ks{tl, ct, tp, rs, g, +fs, hols, el}:
      KOk{sp.fl(fs, s), Ks{tl, ct, tp, rs, g, fs, hols, el}}

# the file a span points into, for name_show
def K.fl(s: C.Sp) -> K(S.Fl):
  st => K.fl.go(s, st)

def K.set_tl.go(m: Map<&2, W.Td>, st: Ks) -> KR<Unit>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      KOk{Unit{}, Ks{m, ct, tp, rs, g, fs, hols, el}}

def K.set_tl(m: Map<&2, W.Td>) -> K(Unit):
  st => K.set_tl.go(m, st)

def K.set_td.go(k: String, t: W.Td, st: Ks) -> KR<Unit>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      KOk{Unit{}, Ks{Map.set(&2, W.Td, tl, k, t), ct, tp, rs, g, fs, hols, el}}

# book.tlds[k] = t
def K.set_td(k: String, t: W.Td) -> K(Unit):
  st => K.set_td.go(k, t, st)

def K.tp.go(+k: String, st: Ks) -> KR<Map<&2, String>>:
  match st:
    case Ks{tl, ct, +tp, rs, g, fs, hols, el}:
      KOk{C.mp.get(Map<&2, String>, Map.new(&2, String), tp, k), Ks{tl, ct, tp, rs, g, fs, hols, el}}

# book.tmps[k] (empty when k has none yet)
def K.tp(k: String) -> K(Map<&2, String>):
  st => K.tp.go(k, st)

def K.set_tp.go(k: String, m: Map<&2, String>, st: Ks) -> KR<Unit>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      KOk{Unit{}, Ks{tl, ct, Map.set(&2, Map<&2, String>, tp, k, m), rs, g, fs, hols, el}}

def K.set_tp(k: String, m: Map<&2, String>) -> K(Unit):
  st => K.set_tp.go(k, m, st)

def K.gid.go(st: Ks) -> KR<U32>:
  match st:
    case Ks{tl, ct, tp, rs, +g, fs, hols, el}:
      KOk{(g + 1 : U32), Ks{tl, ct, tp, rs, (g + 1 : U32), fs, hols, el}}

# a fresh kind tag
def K.gid() -> K(U32):
  st => K.gid.go(st)

def K.rs_swap.go(m: Map<&2, Bool>, st: Ks) -> KR<Map<&2, Bool>>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      KOk{rs, Ks{tl, ct, tp, m, g, fs, hols, el}}

# the names so far, m in their place
def K.rs_swap(m: Map<&2, Bool>) -> K(Map<&2, Bool>):
  st => K.rs_swap.go(m, st)

def K.quiet.go(rs0: Map<&2, Bool>, r: KR<KV>) -> KR<KV>:
  match r:
    case KOk{v, Ks{tl, ct, tp, rs, g, fs, hols, el}}:
      KOk{v, Ks{tl, ct, tp, rs0, g, fs, hols, el}}
    case KErr{e}:
      KErr{e}

def K.quiet.at(m: K(KV), st: Ks) -> KR<KV>:
  match st:
    case Ks{tl, ct, tp, +rs, g, fs, hols, el}:
      K.quiet.go(rs, m(Ks{tl, ct, tp, rs, g, fs, hols, el}))

# m, its names dropped: a premise whose elaborated term bend.ts drops
def K.quiet(m: K(KV)) -> K(KV):
  st => K.quiet.at(m, st)

def K.hols.go(st: Ks) -> KR<Unit>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      KOk{Unit{}, Ks{tl, ct, tp, rs, g, fs, (hols + 1 : U32), el}}

# book.hols += 1
def K.hol() -> K(Unit):
  st => K.hols.go(st)

# Names (term_refs)
# -----------------

def hb.vals(bs: List<&2, H.HB>) -> List<&2, H.H>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{H.HB{k, i, q, v}, t}:
      v <> hb.vals(t)

def rs.put.at(z: Bool, m: Map<&2, Bool>, k: String) -> Map<&2, Bool>:
  match z:
    case True{}:
      m
    case False{}:
      Map.set(&2, Bool, m, k, True{})

# m with k in it: a key already there is left as it is (rs holds only
# True, so Map.set would answer the same map), found by a lent walk
# (mp.mem) instead of a set's walk that takes the path apart and builds it
# again: most of a check's names are its types' few, met at every node
def rs.put(+m: Map<&2, Bool>, +k: String) -> Map<&2, Bool>:
  rs.put.at(C.mp.mem(Bool, m, k), m, k)

# the names in the first-order part of the terms hs (a binder's closure is
# a JS function there, which term_refs does not enter)
def rs.go(fuel: Nat, hs: List<&2, H.H>, m: Map<&2, Bool>) -> Map<&2, Bool>:
  match fuel hs:
    case 0n _:
      m
    case _ Nil{}:
      m
    case 1n+f Con{h, r}:
      match h:
        case H.HRef{k, s, b}:
          rs.go(f, r, rs.put(m, k))
        case H.HAdt{k, xs, rr, s}:
          rs.go(f, List.append(&2, H.H, xs, r), rs.put(m, k))
        case H.HVal{k, i, s, v}:
          rs.go(f, v <> r, m)
        case H.HLet{bs, cl, s}:
          rs.go(f, List.append(&2, H.H, hb.vals(bs), r), m)
        case H.HTyp{g, s}:
          rs.go(f, g <> r, m)
        case H.HMin{a, b, s}:
          rs.go(f, a <> b <> r, m)
        case H.HAll{q, k, i, A, cl, s}:
          rs.go(f, A <> r, m)
        case H.HApp{a, x, s}:
          rs.go(f, a <> x <> r, m)
        case H.HCtr{k, xs, s}:
          rs.go(f, List.append(&2, H.H, xs, r), m)
        case H.HMat{k, a, b, s}:
          rs.go(f, a <> b <> r, m)
        case H.HEql{a, b, A, s}:
          rs.go(f, a <> b <> A <> r, m)
        case H.HRwt{e, a, b, s}:
          rs.go(f, e <> a <> b <> r, m)
        case H.HAnn{x, A, s}:
          rs.go(f, x <> A <> r, m)
        case _:
          rs.go(f, r, m)

def rs.of(h: H.H, m: Map<&2, Bool>) -> Map<&2, Bool>:
  rs.go(4294967295n, [h], m)

def K.ref.go(h: H.H, st: Ks) -> KR<Unit>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      KOk{Unit{}, Ks{tl, ct, tp, rs.of(h, rs), g, fs, hols, el}}

# an elaborated node's type, in its share cell
def K.ref(h: H.H) -> K(Unit):
  st => K.ref.go(h, st)

def K.refk.go(k: String, st: Ks) -> KR<Unit>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      KOk{Unit{}, Ks{tl, ct, tp, rs.put(rs, k), g, fs, hols, el}}

# an elaborated Ref or ADT node's name
def K.refk(k: String) -> K(Unit):
  st => K.refk.go(k, st)

# The book's entries
# ------------------

def td.is_def(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      True{}
    case _:
      False{}

def td.is_adt(t: W.Td) -> Bool:
  match t:
    case W.TdAdt{n, g, T, c, b}:
      True{}
    case _:
      False{}

def td.x(t: W.Td) -> U32:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      x
    case _:
      0

def td.T(t: W.Td) -> H.H:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      T
    case W.TdAdt{n, g, T, c, b}:
      T
    case W.TdNo{}:
      H.HHol{"bendbis: td.T", C.NoSp{}}

def td.v(t: W.Td) -> H.H:
  match t:
    case W.TdDef{n, x, T, Some{v}, b, u, ffi, l, rs}:
      v
    case _:
      H.HHol{"bendbis: td.v", C.NoSp{}}

def td.has_v(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, Some{v}, b, u, ffi, l, rs}:
      True{}
    case _:
      False{}

def td.b(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      b
    case W.TdAdt{n, g, T, c, b}:
      b
    case W.TdNo{}:
      False{}

def td.u(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      u
    case _:
      False{}

def td.ffi(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      ffi
    case _:
      False{}

# a def with no body yet, not foreign
def td.bodiless(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, None{}, b, u, ffi, l, rs}:
      Bool.not(ffi)
    case _:
      False{}

def td.is_no(t: W.Td) -> Bool:
  match t:
    case W.TdNo{}:
      True{}
    case _:
      False{}

def td.has(m: Map<&2, W.Td>, +k: String) -> Bool:
  Bool.not(td.is_no(W.td.get(m, k)))

def cr.k(c: W.Cr) -> String:
  match c:
    case W.Cr{k, n, T, f}:
      k

def cr.n(c: W.Cr) -> U32:
  match c:
    case W.Cr{k, n, T, f}:
      n

def cr.T(c: W.Cr) -> H.H:
  match c:
    case W.Cr{k, n, T, f}:
      T

def cr.f(c: W.Cr) -> String:
  match c:
    case W.Cr{k, n, T, f}:
      f

# infer-ref's two tests, each part read only when the parts before it do
# not decide (Bool.and evaluates both): gen, a template referred to from a
# def that is not one (k's def read only for a template), and bad, a
# bodiless def that may not be called yet
def ref.gen(z: Bool, bk: Map<&2, W.Td>, dn: String) -> Bool:
  match z:
    case True{}:
      U32.is_eq(td.x(W.td.get(bk, dn)), 0)
    case False{}:
      False{}

def ref.bad.k(z: Bool, k: String, dn: String) -> Bool:
  match z:
    case True{}:
      Bool.not(C.nm.eq(k, dn))
    case False{}:
      False{}

def ref.bad(z: Bool, b: Bool, u: Bool, gen: Bool, k: String, dn: String) -> Bool:
  match z:
    case True{}:
      ref.bad.k(Bool.or(Bool.and(Bool.not(b), Bool.not(u)), gen), k, dn)
    case False{}:
      False{}

# hit: the constructor before cs was k (each walk stops there)
def cr.has.go(cs: List<&2, W.Cr>, +k: String, hit: Bool) -> Bool:
  match cs hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{W.Cr{j, n, T, f}, t} False{}:
      cr.has.go(t, k, C.nm.eq(j, k))

def cr.has(cs: List<&2, W.Cr>, +k: String) -> Bool:
  cr.has.go(cs, k, False{})

def cr.get.go(cs: List<&2, W.Cr>, +k: String, hit: Bool, c: W.Cr) -> W.Cr:
  match cs hit:
    case _ True{}:
      c
    case Nil{} False{}:
      W.Cr{"", 0, H.HEfq{C.NoSp{}}, ""}
    case Con{W.Cr{+j, n, T, f}, t} False{}:
      cr.get.go(t, k, C.nm.eq(j, k), W.Cr{j, n, T, f})

def cr.get(cs: List<&2, W.Cr>, +k: String) -> W.Cr:
  cr.get.go(cs, k, False{}, W.Cr{"", 0, H.HEfq{C.NoSp{}}, ""})

# the constructors not in r
def cr.keep(z: Bool, c: W.Cr, rest: List<&2, W.Cr>) -> List<&2, W.Cr>:
  match z:
    case True{}:
      rest
    case False{}:
      c <> rest

def cr.drop(cs: List<&2, W.Cr>, +r: List<&2, String>) -> List<&2, W.Cr>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{W.Cr{+j, n, T, f}, t}:
      cr.keep(W.strs.has(r, j), W.Cr{j, n, T, f}, cr.drop(t, r))

def cr.names(cs: List<&2, W.Cr>) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{W.Cr{j, n, T, f}, Nil{}}:
      S.name.key(j)
    case Con{W.Cr{j, n, T, f}, t}:
      S.name.key(j) ++ ", " ++ cr.names(t)

def ct.has(m: Map<&2, W.Cr>, +k: String) -> Bool:
  C.mp.has(W.Cr, m, k)

def ct.get(m: Map<&2, W.Cr>, +k: String) -> W.Cr:
  C.mp.get(W.Cr, W.Cr{"", 0, H.HEfq{C.NoSp{}}, ""}, m, k)

# Terms read off a computed value
# -------------------------------

def h.is_all(t: H.H) -> Bool:
  match t:
    case H.HAll{q, k, i, A, cl, s}:
      True{}
    case _:
      False{}

def h.all.q(t: H.H) -> C.Q:
  match t:
    case H.HAll{q, k, i, A, cl, s}:
      q
    case _:
      C.QL{}

def h.all.k(t: H.H) -> String:
  match t:
    case H.HAll{q, k, i, A, cl, s}:
      k
    case _:
      "_"

def h.all.i(t: H.H) -> U32:
  match t:
    case H.HAll{q, k, i, A, cl, s}:
      i
    case _:
      0

def h.all.A(t: H.H) -> H.H:
  match t:
    case H.HAll{q, k, i, A, cl, s}:
      A
    case _:
      H.HEfq{C.NoSp{}}

def h.all.cl(t: H.H) -> H.Cl:
  match t:
    case H.HAll{q, k, i, A, cl, s}:
      cl
    case _:
      H.ClK{H.HEfq{C.NoSp{}}}

def h.is_adt(t: H.H) -> Bool:
  match t:
    case H.HAdt{k, x, r, s}:
      True{}
    case _:
      False{}

def h.adt.k(t: H.H) -> String:
  match t:
    case H.HAdt{k, x, r, s}:
      k
    case _:
      ""

def h.adt.x(t: H.H) -> List<&2, H.H>:
  match t:
    case H.HAdt{k, x, r, s}:
      x
    case _:
      Nil{}

def h.adt.r(t: H.H) -> List<&2, String>:
  match t:
    case H.HAdt{k, x, r, s}:
      r
    case _:
      Nil{}

def h.is_eql(t: H.H) -> Bool:
  match t:
    case H.HEql{a, b, T, s}:
      True{}
    case _:
      False{}

def h.eql.a(t: H.H) -> H.H:
  match t:
    case H.HEql{a, b, T, s}:
      a
    case _:
      H.HEfq{C.NoSp{}}

def h.eql.b(t: H.H) -> H.H:
  match t:
    case H.HEql{a, b, T, s}:
      b
    case _:
      H.HEfq{C.NoSp{}}

def h.eql.T(t: H.H) -> H.H:
  match t:
    case H.HEql{a, b, T, s}:
      T
    case _:
      H.HEfq{C.NoSp{}}

def h.is_mat(t: H.H) -> Bool:
  match t:
    case H.HMat{k, h, m, s}:
      True{}
    case _:
      False{}

def h.is_ctr(t: H.H) -> Bool:
  match t:
    case H.HCtr{k, x, s}:
      True{}
    case _:
      False{}

def h.ctr.k(t: H.H) -> String:
  match t:
    case H.HCtr{k, x, s}:
      k
    case _:
      ""

def h.is_sigma(t: H.H) -> Bool:
  match t:
    case H.HAdt{k, x, r, s}:
      String.eq(k, "Sigma")
    case _:
      False{}

def hs.len(xs: List<&2, H.H>) -> U32:
  U32.from_nat(List.length(&2, H.H, xs))

def hs.drop(xs: List<&2, H.H>, n: U32) -> List<&2, H.H>:
  List.drop(&2, H.H, xs, U32.to_nat(n))

def hs.take(xs: List<&2, H.H>, n: U32) -> List<&2, H.H>:
  List.take(&2, H.H, xs, U32.to_nat(n))

# xs.reduce((f, a) => term_apply(f, a), f)
def hs.apply.go(xs: List<&2, H.H>, f: H.H) -> H.H:
  match xs:
    case Nil{}:
      f
    case Con{x, t}:
      hs.apply.go(t, W.ap(f, x, C.NoSp{}))

def hs.apply(f: H.H, xs: List<&2, H.H>) -> H.H:
  hs.apply.go(xs, f)

# term_unapply(t)[1]
def h.args.go(t: H.H, acc: List<&2, H.H>) -> List<&2, H.H>:
  match t:
    case H.HApp{f, x, s}:
      h.args.go(f, x <> acc)
    case _:
      acc

def h.args(t: H.H) -> List<&2, H.H>:
  h.args.go(t, Nil{})

# term_lower(t, d)
def low.of(r: H.HR) -> C.Tm:
  match r:
    case H.HRT{t}:
      t
    case _:
      C.THol{"bendbis: term_lower failed", C.NoSp{}}

def low(h: H.H, d: U32) -> C.Tm:
  low.of(H.hm.go(W.FUEL(), Nil{}, H.JL{h, d}))

# term_descend
# ------------

type Cm is Data:
  CmEQ{}
  CmLT{}
  CmGT{}

def cm.is_eq(c: Cm) -> Bool:
  match c:
    case CmEQ{}:
      True{}
    case _:
      False{}

def cm.is_gt(c: Cm) -> Bool:
  match c:
    case CmGT{}:
      True{}
    case _:
      False{}

def cm.is_lt(c: Cm) -> Bool:
  match c:
    case CmLT{}:
      True{}
    case _:
      False{}

# a descent to make: term_descend(q, a, p), its Ctr case's field loop (the
# fields of a and p, the order so far, the index), or its second loop
# (does a descend, not GT, into a field of p other than bad's)
type Dj is Data:
  DjOne{q: C.Q, a: H.H, p: H.H}
  DjCol{s: H.H, pc: H.H}
  DjCol2{pc: H.H, x: H.H}
  DjCtr{z: Bool, a: H.H, p: H.H}
  DjFlds{as: List<&2, H.H>, ps: List<&2, H.H>, ord: Cm, j: U32, a: H.H, pall: List<&2, H.H>}
  DjFld{fld: Cm, as: List<&2, H.H>, ps: List<&2, H.H>, ord: Cm, j: U32, a: H.H, pall: List<&2, H.H>}
  DjAny{a: H.H, ps: List<&2, H.H>, j: U32, bad: U32}
  DjAnyS{skip: Bool, a: H.H, y: H.H, ps: List<&2, H.H>, j: U32, bad: U32}
  DjAny2{r: Cm, a: H.H, ps: List<&2, H.H>, j: U32, bad: U32}

def ctr.same(a: H.H, p: H.H) -> Bool:
  match a p:
    case H.HCtr{+k1, +x1, s1} H.HCtr{+k2, +x2, s2}:
      Bool.and(C.nm.eq(k1, k2), U32.is_eq(hs.len(x1), hs.len(x2)))
    case _ _:
      False{}

def h.ctr.x(t: H.H) -> List<&2, H.H>:
  match t:
    case H.HCtr{k, x, s}:
      x
    case _:
      Nil{}

def desc.go(+fuel: Nat, j: Dj) -> Cm:
  match fuel j:
    case 0n _:
      CmGT{}
    case 1n+f DjOne{q, a, p}:
      match q:
        case C.QN{}:
          CmEQ{}
        case _:
          desc.go(f, DjCol{H.h.strip(a), H.h.strip(p)})
    case 1n+f DjCol{+s, +pc}:
      desc.go(f, DjCol2{pc, Bool.pick(H.H, Bool.and(W.is.lit(s), W.is.ctr(pc)), W.lit_step(s), s)})
    case 1n+f DjCol2{pc, +x}:
          match pc:
            case H.HVar{k, +i, u}:
              match x:
                case H.HVar{k2, +i2, u2}:
                  Bool.pick(Cm, U32.is_eq(i, i2), CmEQ{}, CmGT{})
                case H.HVal{k2, +i2, u2, v2}:
                  Bool.pick(Cm, U32.is_eq(i, i2), CmEQ{}, CmGT{})
                case _:
                  CmGT{}
            case H.HVal{k, +i, u, v}:
              match x:
                case H.HVar{k2, +i2, u2}:
                  Bool.pick(Cm, U32.is_eq(i, i2), CmEQ{}, CmGT{})
                case H.HVal{k2, +i2, u2, v2}:
                  Bool.pick(Cm, U32.is_eq(i, i2), CmEQ{}, CmGT{})
                case _:
                  CmGT{}
            case H.HCtr{+k, +xs, +u}:
              desc.go(f, DjCtr{ctr.same(x, H.HCtr{k, xs, u}), x, H.HCtr{k, xs, u}})
            case _:
              CmGT{}
    case 1n+f DjCtr{z, +a, +p}:
      match z:
        case True{}:
          desc.go(f, DjFlds{h.ctr.x(a), h.ctr.x(p), CmEQ{}, 0, a, h.ctr.x(p)})
        case False{}:
          desc.go(f, DjAny{a, h.ctr.x(p), 0, C.NONE()})
    case 1n+f DjFlds{as, ps, ord, +j, +a, +pall}:
      match as ps:
        case Con{x, xt} Con{y, yt}:
          desc.go(f, DjFld{desc.go(f, DjOne{C.QL{}, x, y}), xt, yt, ord, j, a, pall})
        case _ _:
          ord
    case 1n+f DjFld{+fld, as, ps, ord, +j, a, pall}:
      match fld:
        case CmGT{}:
          desc.go(f, DjAny{a, pall, 0, j})
        case CmEQ{}:
          desc.go(f, DjFlds{as, ps, ord, (j + 1 : U32), a, pall})
        case _:
          desc.go(f, DjFlds{as, ps, fld, (j + 1 : U32), a, pall})
    case 1n+f DjAny{+a, ps, +j, +bad}:
      match ps:
        case Nil{}:
          CmGT{}
        case Con{y, yt}:
          desc.go(f, DjAnyS{U32.is_eq(j, bad), a, y, yt, j, bad})
    case 1n+f DjAnyS{skip, +a, y, yt, +j, +bad}:
      match skip:
        case True{}:
          desc.go(f, DjAny{a, yt, (j + 1 : U32), bad})
        case False{}:
          desc.go(f, DjAny2{desc.go(f, DjOne{C.QL{}, a, y}), a, yt, j, bad})
    case 1n+f DjAny2{r, a, ps, +j, bad}:
      match r:
        case CmGT{}:
          desc.go(f, DjAny{a, ps, (j + 1 : U32), bad})
        case _:
          CmLT{}

def desc(q: C.Q, a: H.H, p: H.H) -> Cm:
  desc.go(4294967295n, DjOne{q, a, p})

def q.first(qs: List<&2, C.Q>) -> C.Q:
  match qs:
    case Con{q, t}:
      q
    case Nil{}:
      C.QL{}

def desc.cols.go(xs: List<&2, H.H>, cols: List<&2, H.H>, ord: Cm, +qs: List<&2, C.Q>) -> Cm:
  match xs cols ord:
    case Con{x, xt} Con{c, ct} CmEQ{}:
      desc.cols.go(xt, ct, desc(q.first(qs), x, c), List.tail(&2, C.Q, qs))
    case _ _ ord:
      ord

# infer-ref's descent: the arguments against the lhs columns, left to
# right, while EQ
def desc.cols(qs: List<&2, C.Q>, xs: List<&2, H.H>, cols: List<&2, H.H>) -> Cm:
  desc.cols.go(xs, cols, CmEQ{}, qs)

# term_key
# --------

type Tj is Data:
  TjT{t: C.Tm}
  TjL{ts: List<&2, C.Tm>}

def js.hex.go(+n: U32, +k: Nat) -> String:
  match k:
    case 0n:
      ""
    case 1n+m:
      +d = ((n >> Nat.mul(m, 4n) : U32) .&. 15 : U32)
      Bool.pick(String, U32.is_lt(d, 10), U32.show(d), String.from_list([Chr{(d + 87 : U32)}])) ++ js.hex.go(n, m)

def js.u(+n: U32) -> String:
  "\\u" ++ js.hex.go(n, 4n)

# JSON.stringify's escapes for a string's units (a lone surrogate as \u)
def js.next.lo(xs: List<&2, U32>) -> Bool:
  match xs:
    case Con{+c, t}:
      Bool.and(U32.is_ge(c, 56320), U32.is_lt(c, 57344))
    case Nil{}:
      False{}

# a unit as JSON.stringify writes it: its escape, \u for u (a control or
# lone surrogate), else itself; one branch is built (Bool.pick built the
# \u form of every unit three times over)
def js.esc.u(u: Bool, +c: U32) -> String:
  match u:
    case True{}:
      js.u(c)
    case False{}:
      T.str([c])

def js.esc.at(+c: U32, u: Bool) -> String:
  match c:
    case 34:
      "\\\""
    case 92:
      "\\\\"
    case 8:
      "\\b"
    case 12:
      "\\f"
    case 10:
      "\\n"
    case 13:
      "\\r"
    case 9:
      "\\t"
    case _:
      js.esc.u(u, c)

def js.esc(xs: List<&2, U32>, prev: Bool) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{+c, +t}:
      +hi = Bool.and(U32.is_ge(c, 55296), U32.is_lt(c, 56320))
      +lo = Bool.and(U32.is_ge(c, 56320), U32.is_lt(c, 57344))
      +nlo = js.next.lo(t)
      js.esc.at(c, Bool.or(U32.is_lt(c, 32), Bool.or(Bool.and(hi, Bool.not(nlo)), Bool.and(lo, Bool.not(prev)))))
      ++ js.esc(t, Bool.and(hi, nlo))

def js.str(s: String) -> String:
  "\"" ++ js.esc(T.units(s), False{}) ++ "\""

def js.q(q: C.Q) -> String:
  match q:
    case C.QN{}:
      "{\"$\":\"None\"}"
    case C.QL{}:
      "{\"$\":\"Lone\"}"
    case C.QM{}:
      "{\"$\":\"Many\"}"

def js.int(+i: U32) -> String:
  S.int.show(i)

def js.strs(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{x, Nil{}}:
      js.str(x)
    case Con{x, t}:
      js.str(x) ++ "," ++ js.strs(t)

def js.bnd.k(bs: List<&2, C.Bnd>) -> List<&2, String>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{C.Bnd{k, i, q, v}, t}:
      k <> js.bnd.k(t)

def js.bnd.i(bs: List<&2, C.Bnd>) -> String:
  match bs:
    case Nil{}:
      ""
    case Con{C.Bnd{k, +i, q, v}, Nil{}}:
      js.int(i)
    case Con{C.Bnd{k, +i, q, v}, t}:
      js.int(i) ++ "," ++ js.bnd.i(t)

def js.bnd.q(bs: List<&2, C.Bnd>) -> String:
  match bs:
    case Nil{}:
      ""
    case Con{C.Bnd{k, i, q, v}, Nil{}}:
      js.q(q)
    case Con{C.Bnd{k, i, q, v}, t}:
      js.q(q) ++ "," ++ js.bnd.q(t)

def js.lit(+k: String, v: String) -> String:
  "{\"$\":\"Lit\",\"k\":\"" ++ k ++ "\",\"v\":" ++ v ++ "}"

# js.go's text put in front of acc: each piece is consed on once, so a
# key costs its length (js.go's nested ++ copied a child's text once per
# ancestor, the length times the depth)
def js.put(+fuel: Nat, j: Tj, acc: String) -> String:
  match fuel j:
    case 0n _:
      "..." ++ acc
    case 1n+f TjL{ts}:
      match ts:
        case Nil{}:
          acc
        case Con{t, Nil{}}:
          js.put(f, TjT{t}, acc)
        case Con{t, r}:
          js.put(f, TjT{t}, "," ++ js.put(f, TjL{r}, acc))
    case 1n+f TjT{t}:
      match t:
        case C.TVar{k, +i, s}:
          "{\"$\":\"Var\",\"k\":" ++ js.str(k) ++ ",\"i\":" ++ js.int(i) ++ "}" ++ acc
        case C.TVr{k, +i, s, r}:
          "{\"$\":\"Var\",\"k\":" ++ js.str(k) ++ ",\"i\":" ++ js.int(i) ++ "}" ++ acc
        case C.TRef{k, s, b}:
          "{\"$\":\"Ref\",\"k\":" ++ js.str(k) ++ Bool.pick(String, b, ",\"b\":true", "") ++ "}" ++ acc
        case C.TSub{i, v, b, s}:
          js.put(f, TjT{b}, acc)
        case C.TLet{+bs, b, s}:
          "{\"$\":\"Let\",\"k\":[" ++ js.strs(js.bnd.k(bs)) ++ "],\"i\":[" ++ js.bnd.i(bs) ++ "],\"q\":[" ++ js.bnd.q(bs) ++ "],\"v\":[" ++ js.put(f, TjL{C.bnd.vals(bs)}, "],\"f\":" ++ js.put(f, TjT{b}, "}" ++ acc))
        case C.TTyp{g, s}:
          "{\"$\":\"Typ\",\"g\":" ++ js.put(f, TjT{g}, "}" ++ acc)
        case C.TQnt{s}:
          "{\"$\":\"Qnt\"}" ++ acc
        case C.TQua{q, s}:
          "{\"$\":\"Qua\",\"q\":" ++ js.q(q) ++ "}" ++ acc
        case C.TMin{a, b, s}:
          "{\"$\":\"Min\",\"a\":" ++ js.put(f, TjT{a}, ",\"b\":" ++ js.put(f, TjT{b}, "}" ++ acc))
        case C.TAll{q, k, +i, A, B, s}:
          "{\"$\":\"All\",\"q\":" ++ js.q(q) ++ ",\"k\":" ++ js.str(k) ++ ",\"i\":" ++ js.int(i) ++ ",\"A\":" ++ js.put(f, TjT{A}, ",\"B\":" ++ js.put(f, TjT{B}, "}" ++ acc))
        case C.TLam{k, +i, b, s, q}:
          "{\"$\":\"Lam\",\"k\":" ++ js.str(k) ++ ",\"i\":" ++ js.int(i) ++ ",\"f\":" ++ js.put(f, TjT{b}, ",\"q\":" ++ js.q(q) ++ "}" ++ acc)
        case C.TApp{a, x, s}:
          "{\"$\":\"App\",\"f\":" ++ js.put(f, TjT{a}, ",\"x\":" ++ js.put(f, TjT{x}, "}" ++ acc))
        case C.TAdt{k, xs, r, s}:
          "{\"$\":\"ADT\",\"k\":" ++ js.str(k) ++ ",\"x\":[" ++ js.put(f, TjL{xs}, "],\"r\":[" ++ js.strs(r) ++ "]}" ++ acc)
        case C.TCtr{k, xs, s}:
          "{\"$\":\"Ctr\",\"k\":" ++ js.str(k) ++ ",\"x\":[" ++ js.put(f, TjL{xs}, "]}" ++ acc)
        case C.TNat{+v, s}:
          js.lit("Nat", U32.show(v)) ++ acc
        case C.TU32{+v, s}:
          js.lit("U32", U32.show(v)) ++ acc
        case C.TF32{+v, s}:
          js.lit("F32", U32.show(v)) ++ acc
        case C.TStr{v, s}:
          js.lit("String", "\"" ++ js.esc(v, False{}) ++ "\"") ++ acc
        case C.TMat{k, h, m, s}:
          "{\"$\":\"Mat\",\"k\":" ++ js.str(k) ++ ",\"h\":" ++ js.put(f, TjT{h}, ",\"m\":" ++ js.put(f, TjT{m}, "}" ++ acc))
        case C.TEfq{s}:
          "{\"$\":\"Efq\"}" ++ acc
        case C.TEql{a, b, A, s}:
          "{\"$\":\"Eql\",\"a\":" ++ js.put(f, TjT{a}, ",\"b\":" ++ js.put(f, TjT{b}, ",\"T\":" ++ js.put(f, TjT{A}, "}" ++ acc)))
        case C.TRfl{s}:
          "{\"$\":\"Rfl\"}" ++ acc
        case C.TRwt{e, a, b, s}:
          "{\"$\":\"Rwt\",\"e\":" ++ js.put(f, TjT{e}, ",\"p\":" ++ js.put(f, TjT{a}, ",\"f\":" ++ js.put(f, TjT{b}, "}" ++ acc)))
        case C.THol{k, s}:
          "{\"$\":\"Hol\",\"k\":" ++ js.str(k) ++ "}" ++ acc
        case C.TAnn{x, A, s}:
          "{\"$\":\"Ann\",\"x\":" ++ js.put(f, TjT{x}, ",\"T\":" ++ js.put(f, TjT{A}, "}" ++ acc))

def js.go(+fuel: Nat, j: Tj) -> String:
  js.put(fuel, j, "")

def tkey.go(xs: List<&2, H.H>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{x, Nil{}}:
      js.go(4294967295n, TjT{low(x, 0)})
    case Con{x, t}:
      js.go(4294967295n, TjT{low(x, 0)}) ++ "\n" ++ tkey.go(t)

# xs.map((a) => term_key(term_lower(a))).join("\n")
def tkey(xs: List<&2, H.H>) -> String:
  tkey.go(xs)

# a new instance's name: bend.ts's, k~ and the template's count of
# instances; or, where the instances hold the mark "~" (Valid's parallel
# book_valid), k~~ and its key, so that any order of the events that mint
# it names it the same (a name no def, ~ binder or bend.ts instance has)
def inst.name(seq: Bool, +k: String, +key: String, +tp: Map<&2, String>) -> String:
  match seq:
    case True{}:
      k ++ "~" ++ U32.show(U32.from_nat(Map.size(&2, String, tp)))
    case False{}:
      k ++ "~~" ++ key

# Rules read as helpers (no premise to check)
# -------------------------------------------

# a do block's note at an unknown k.pure or k.bind
def do.note.at(+fl: S.Fl, +k: String, +n: Nat) -> Maybe<&2, String>:
  +e = S.name.show(fl, String.take(k, n))
  Some{"Note: a do block on " ++ e ++ " calls " ++ e ++ ".bind and " ++ e ++ ".pure"}

def do.note.if(z: Bool, +fl: S.Fl, +k: String, +n: Nat) -> Maybe<&2, String>:
  match z:
    case True{}:
      do.note.at(fl, k, Nat.sub(n, 5n))
    case False{}:
      None{}

def do.note(+fl: S.Fl, +k: String) -> Maybe<&2, String>:
  +n = String.length(k)
  do.note.if(Bool.and(Nat.is_gt(n, 5n), Bool.or(String.ends_with(k, ".pure"), String.ends_with(k, ".bind"))), fl, k, n)

# infer-err: a term with no rule to infer it
def ierr(+tm: H.H, +ct: Map<&2, W.Cr>, ctx: Cx, dn: String, st: Ks) -> KR<KV>:
  +t = W.lit_step(tm)
  +ex : String = Bool.pick(String, Bool.and(h.is_ctr(t), Bool.not(ct.has(ct, h.ctr.k(t)))), "a declared constructor", "an annotated term (cannot infer)")
  K.err(KV, ctx, ExS{ex}, Some{ExH{tm}}, H.h.s(tm), Some{dn}, None{}, 0, st)

# book_adt's errors, on the state given (no closure applied, so the
# checker stays fork-free, DESIGN.md R3): k unknown, or (n) a def's
def kadt.no(r: KR<S.Fl>, +k: String, +s: C.Sp, +ctx: Cx, +dn: Maybe<&2, String>) -> KR<KV>:
  match r:
    case KOk{+fl, st}:
      K.err(KV, ctx, ExS{"a declared datatype (unknown: " ++ S.name.show(fl, k) ++ ")"}, None{}, s, dn, None{}, 0, st)
    case KErr{e}:
      KErr{e}

def kadt.def(r: KR<S.Fl>, +n: U32, +k: String, +s: C.Sp, +ctx: Cx, +dn: Maybe<&2, String>) -> KR<KV>:
  match r:
    case KOk{+fl, st}:
      +ks : String = S.name.show(fl, k)
      K.err(KV, ctx, ExS{"a declared datatype"}, None{}, s, dn, Some{"Note: " ++ ks ++ " is a def" ++ Bool.pick(String, U32.is_eq(n, 0), " with no arguments: write it as " ++ ks, ": write its arguments as ()")}, 0, st)
    case KErr{e}:
      KErr{e}

# book_adt, on the state given
def kadt.at(td: W.Td, +k: String, r: List<&2, String>, +s: C.Sp, +ctx: Cx, +dn: Maybe<&2, String>, st: Ks) -> KR<KV>:
  match td:
    case W.TdAdt{n, g, T, c, b}:
      KOk{VA{n, T, cr.drop(c, r)}, st}
    case W.TdNo{}:
      kadt.no(K.fl.go(s, st), k, s, ctx, dn)
    case W.TdDef{+n, x, T, v, b, u, ffi, l, rs}:
      kadt.def(K.fl.go(s, st), n, k, s, ctx, dn)

# book_adt
def kadt(td: W.Td, +k: String, r: List<&2, String>, +s: C.Sp, +ctx: Cx, +dn: Maybe<&2, String>) -> K(KV):
  st => kadt.at(td, k, r, s, ctx, dn, st)

# check-ctr's reads when they all succeed (the rule's success path): ty's
# whnf a datatype of the book, k its first constructor of that name, not
# refined away (r), with n fields: the datatype's arguments and that
# constructor's telescope. Else CfNo, and the rule makes its reads again
# for its error. The same entry as cr.get(cr.drop(cs, r), k): cr.drop
# keeps the order and drops only names in r, k's among them iff k is
type CF is Data:
  CfOk{xs: List<&2, H.H>, T: H.H}
  CfNo{}

def cr.hit(z: Bool, c: W.Cr) -> Maybe<&2, W.Cr>:
  match z:
    case True{}:
      Some{c}
    case False{}:
      None{}

def cr.find.go(cs: List<&2, W.Cr>, +k: String, hit: Maybe<&2, W.Cr>) -> Maybe<&2, W.Cr>:
  match cs hit:
    case _ Some{c}:
      Some{c}
    case Nil{} None{}:
      None{}
    case Con{W.Cr{+j, n, T, f}, t} None{}:
      cr.find.go(t, k, cr.hit(C.nm.eq(j, k), W.Cr{j, n, T, f}))

def ctr.find.n(z: Bool, xs: List<&2, H.H>, T: H.H) -> CF:
  match z:
    case True{}:
      CfOk{xs, T}
    case False{}:
      CfNo{}

def ctr.find.cr(c: Maybe<&2, W.Cr>, gone: Bool, xs: List<&2, H.H>, +n: U32) -> CF:
  match c gone:
    case Some{W.Cr{j, m, T, f}} False{}:
      ctr.find.n(U32.is_eq(n, m), xs, T)
    case _ _:
      CfNo{}

def ctr.find.td(td: W.Td, +r: List<&2, String>, xs: List<&2, H.H>, +k: String, +n: U32) -> CF:
  match td:
    case W.TdAdt{an, ag, T, c, b}:
      ctr.find.cr(cr.find.go(c, k, None{}), W.strs.has(r, k), xs, n)
    case _:
      CfNo{}

def ctr.find.adt(z: Bool, +tl: Map<&2, W.Td>, +tw: H.H, +k: String, +n: U32) -> CF:
  match z:
    case True{}:
      ctr.find.td(W.td.get(tl, h.adt.k(tw)), h.adt.r(tw), h.adt.x(tw), k, n)
    case False{}:
      CfNo{}

def ctr.find(+tl: Map<&2, W.Td>, +ty: H.H, +k: String, +n: U32) -> CF:
  +tw : H.H = W.wnf(W.W{tl, tl, False{}}, ty)
  ctr.find.adt(h.is_adt(tw), tl, tw, k, n)

def cf.ok(c: CF) -> Bool:
  match c:
    case CfOk{xs, T}:
      True{}
    case CfNo{}:
      False{}

def cf.xs(c: CF) -> List<&2, H.H>:
  match c:
    case CfOk{xs, T}:
      xs
    case CfNo{}:
      Nil{}

def cf.T(c: CF) -> H.H:
  match c:
    case CfOk{xs, T}:
      T
    case CfNo{}:
      H.HEfq{C.NoSp{}}

# tele_head (the state passed by hand: the book read once, no bind)
def khead.at(z: Bool, t: H.H, ctx: Cx, dn: Maybe<&2, String>, s: C.Sp, st: Ks) -> KR<H.H>:
  match z:
    case True{}:
      KOk{t, st}
    case False{}:
      K.err(H.H, ctx, ExS{"unreachable (a telescope binds its parameters and fields)"}, None{}, s, dn, None{}, 0)(st)

def khead.go(+tel: H.H, +ctx: Cx, +dn: Maybe<&2, String>, +s: C.Sp, st: Ks) -> KR<H.H>:
  match st:
    case Ks{+tl, ct, tp, rs, g, fs, hols, el}:
      +t : H.H = W.wnf(W.W{tl, tl, False{}}, tel)
      khead.at(h.is_all(t), t, ctx, dn, s, Ks{tl, ct, tp, rs, g, fs, hols, el})

def khead(+tel: H.H, +ctx: Cx, +dn: Maybe<&2, String>, +s: C.Sp) -> K(H.H):
  st => khead.go(tel, ctx, dn, s, st)

# tele_fill (the state passed by hand: each parameter's head, then its
# closure applied, in the book after it)
def kfill.step(r: KR<H.H>, x: H.H) -> KR<H.H>:
  match r:
    case KOk{a, Ks{+tl, ct, tp, rs, g, fs, hols, el}}:
      KOk{W.apc(tl, h.all.cl(a), x), Ks{tl, ct, tp, rs, g, fs, hols, el}}
    case KErr{e}:
      KErr{e}

def kfill.go(xs: List<&2, H.H>, r: KR<H.H>, +ctx: Cx, +dn: Maybe<&2, String>, +s: C.Sp) -> KR<H.H>:
  match xs r:
    case _ KErr{e}:
      KErr{e}
    case Nil{} KOk{tel, st}:
      KOk{tel, st}
    case Con{x, t} KOk{tel, st}:
      kfill.go(t, kfill.step(khead.go(tel, ctx, dn, s, st), x), ctx, dn, s)

def kfill(xs: List<&2, H.H>, +tel: H.H, +ctx: Cx, +dn: Maybe<&2, String>, +s: C.Sp) -> K(H.H):
  st => kfill.go(xs, KOk{tel, st}, ctx, dn, s)

def uses.close.at(+o: Maybe<&2, C.Q>, +us: Us, +ctx: Cx, +i: U32, +k: String, +q: C.Q, +s: C.Sp, +dn: String) -> K(Us):
  +u : C.Q = Maybe.default(&2, C.Q, o, C.QN{})
  +none : Bool = Bool.not(Maybe.is_some(&2, C.Q, o))
  K.if(Us, W.q.eq(C.q.join(u, q), q),
    K.pure(Us, Bool.pick(Us, none, us, us.set(us, i, C.QN{}))),
    st => K.err(Us, ctx, ExS{C.q.show(q) ++ k}, Some{ExS{Bool.pick(String, C.q.is_many(u), k ++ " (consumed more than once)", C.q.show(u) ++ k)}}, s, Some{dn}, None{}, 0)(st))

# uses_close
def uses.close(+ctx: Cx, +us: Us, +i: U32, +k: String, +q: C.Q, +s: C.Sp, +dn: String) -> K(Us):
  uses.close.at(us.get(us, i), us, ctx, i, k, q, s, dn)

# check-let's closes, binder by binder
def uses.closes(bs: List<&2, H.HB>, +ctx: Cx, us: Us, +d: U32, +s: C.Sp, +dn: String) -> K(Us):
  match bs:
    case Nil{}:
      K.pure(Us, us)
    case Con{H.HB{k, i, q, v}, t}:
      do K<Us>:
        u2 : Us <- uses.close(ctx, us, d, k, q, s, dn)
        uses.closes(t, ctx, u2, (d + 1 : U32), s, dn)

# term_check_kind's catch: a miss at the kind itself reports at s
def ek.g(e: Ek) -> U32:
  match e:
    case Ek{bk, ctx, exp, obs, spn, dn, nte, g}:
      g

# (its error, not a K step, so ck.go applies no closure: DESIGN.md R3)
def kind.fix.go(z: Bool, e: Ek, q: C.Q, k: String, s: C.Sp) -> KR<KV>:
  match z e:
    case True{} Ek{bk, ctx, exp, obs, spn, dn, nte, g}:
      KErr{Ek{bk, ctx, exp, obs, C.sp.or(s, spn), dn, Bool.pick(Maybe<&2, String>, C.q.is_many(q), Some{"Note: +" ++ k ++ " can be used many times, so its type must be Data."}, None{}), g}}
    case False{} e:
      KErr{e}

def kind.fix(+e: Ek, +gid: U32, q: C.Q, k: String, s: C.Sp) -> KR<KV>:
  kind.fix.go(U32.is_eq(ek.g(e), gid), e, q, k, s)

def obs.var(o: Maybe<&2, Ex>, +d: U32) -> Maybe<&2, String>:
  match o:
    case Some{ExH{H.HVar{k, +i, s}}}:
      Bool.pick(Maybe<&2, String>, U32.is_lt(i, d), Some{k}, None{})
    case Some{ExH{H.HVal{k, +i, s, v}}}:
      Bool.pick(Maybe<&2, String>, U32.is_lt(i, d), Some{k}, None{})
    case _:
      None{}

def inst.var.at(m: Maybe<&2, String>, e: Ek, k: String, +s: C.Sp, b: Bool, ctx: Cx, dn: String) -> K(KV):
  match m e:
    case Some{v} Ek{bk, c, exp, obs, spn, d, nte, g}:
      K.throw(KV, Ek{bk, ctx, ExS{"a template applied to closed ~ arguments (" ++ v ++ " is a variable here, not comptime: pass it at run time)"}, Some{ExH{H.HRef{k, s, b}}}, s, Some{dn}, None{}, 0})
    case None{} e:
      K.throw(KV, e)

# def_inst's catch: a miss that observes a variable of the caller's
def inst.var(e: Ek, k: String, s: C.Sp, b: Bool, ctx: Cx, +d: U32, dn: String) -> K(KV):
  match e:
    case Ek{bk, c, exp, +obs, spn, dd, nte, g}:
      inst.var.at(obs.var(obs, d), Ek{bk, c, exp, obs, spn, dd, nte, g}, k, s, b, ctx, dn)

# the first dt of [k, k's name after its last ':'] that is a datatype
def colon.last(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      String.reverse(acc)
    case SCon{Chr{58}, t}:
      colon.last(t, "")
    case SCon{c, t}:
      colon.last(t, SCon{c, acc})

def dt.find(+bk: Map<&2, W.Td>, +k: String) -> Maybe<&2, String>:
  +k2 = colon.last(k, "")
  Bool.pick(Maybe<&2, String>, td.is_adt(W.td.get(bk, k)), Some{k}, Bool.pick(Maybe<&2, String>, td.is_adt(W.td.get(bk, k2)), Some{k2}, None{}))

def dt.note(fam: Maybe<&2, String>, dt: Maybe<&2, String>) -> Maybe<&2, String>:
  match fam dt:
    case None{} Some{x}:
      Some{"Note: " ++ x ++ " is a datatype: write its arguments as <>"}
    case _ _:
      None{}

def fam.of(+ct: Map<&2, W.Cr>, +k: String) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, ct.has(ct, k), Some{cr.f(ct.get(ct, k))}, None{})

def fam.obs(fam: Maybe<&2, String>, s: C.Sp) -> Ex:
  match fam:
    case None{}:
      ExS{"non-inferrable term"}
    case Some{f}:
      ExH{H.HRef{f, s, False{}}}

# check-any's second note: Data where a pair's type is Sigma
def note.sigma.go(z: Bool, +w: W.W, +tm: H.H) -> Maybe<&2, String>:
  match z:
    case True{}:
      Bool.pick(Maybe<&2, String>, h.is_sigma(W.wnf(w, tm)), Some{"Note: A & B is Type. A pair that is Data is +Sigma<A, _ => B>."}, None{})
    case False{}:
      None{}

def note.sigma(+w: W.W, +ty: H.H, +tm: H.H) -> Maybe<&2, String>:
  note.sigma.go(String.eq(S.term.show(S.NoFl{}, W.snfl(w, ty, 0), 0, Nil{}), "Data"), w, tm)

def note.call.go(z: Bool, +w: W.W, +ty: H.H, +tm: H.H) -> Maybe<&2, String>:
  match z:
    case True{}:
      Some{"Note: this call is missing arguments."}
    case False{}:
      note.sigma(w, ty, tm)

def note.call(z: Bool, +w: W.W, +xty: H.H, +ty: H.H, +tm: H.H) -> Maybe<&2, String>:
  match z:
    case True{}:
      note.call.go(Bool.and(h.is_all(W.wnf(w, xty)), Bool.not(h.is_all(W.wnf(w, ty)))), w, ty, tm)
    case False{}:
      note.sigma(w, ty, tm)

def td.callable(t: W.Td) -> Bool:
  match t:
    case W.TdDef{n, x, T, v, b, u, ffi, l, rs}:
      Bool.not(ffi)
    case _:
      False{}

# check-any's note
def any.note.go(m: Maybe<&2, String>, +w: W.W, +bk: Map<&2, W.Td>, +xty: H.H, +ty: H.H, +tm: H.H) -> Maybe<&2, String>:
  match m:
    case Some{k}:
      note.call(td.callable(W.td.get(bk, k)), w, xty, ty, tm)
    case None{}:
      note.sigma(w, ty, tm)

def any.note(+w: W.W, +bk: Map<&2, W.Td>, es: Es, +xty: H.H, +ty: H.H, +tm: H.H) -> Maybe<&2, String>:
  any.note.go(es.name(es), w, bk, xty, ty, tm)

# let's values as the body reads them: Var(k, d + j) with its value
def let.xs(bs: List<&2, H.HB>, +d: U32) -> List<&2, H.H>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{H.HB{k, i, q, v}, t}:
      H.HVal{k, d, C.NoSp{}, v} <> let.xs(t, (d + 1 : U32))

def hbs.len(bs: List<&2, H.HB>) -> U32:
  U32.from_nat(List.length(&2, H.HB, bs))

# the parameter quantities of a def's type (tele_unbind's doms), from its whnf
def tele.qs.go(fuel: Nat, +w: W.W, t: H.H, +i: U32) -> List<&2, C.Q>:
  match fuel t:
    case 0n _:
      Nil{}
    case 1n+f H.HAll{q, +k, j, A, cl, s}:
      q <> tele.qs.go(f, w, W.wnf(w, W.apc(W.w.real(w), cl, H.HVar{k, i, C.NoSp{}})), (i + 1 : U32))
    case _ _:
      Nil{}

def tele.qs(+w: W.W, t: H.H) -> List<&2, C.Q>:
  tele.qs.go(4294967295n, w, W.wnf(w, t), 0)

def HTYPE(+s: C.Sp) -> H.H:
  H.HTyp{H.HQua{C.QL{}, C.NoSp{}}, s}

# The jobs
# --------

# A job, or a frame: the rest of a rule after one of its premises, as data
# (R2: a do-block's continuation defunctionalized, no closure). ck.go takes
# the value before it as its third argument: a job ignores it (its state
# is the one it runs in), a frame reads it (the premise's answer, and the
# state after it), and an error passes every frame but a catch's.
type KJ is Data:
  JInf{lhs: Lhs, tm: H.H, qt: C.Q, ctx: Cx, d: U32, sp: List<&2, H.H>}
  JIRef{td: W.Td, k: String, s: C.Sp, b: Bool, qt: C.Q, ctx: Cx, d: U32, sp: List<&2, H.H>, lhs: Lhs}
  JChk{lhs: Lhs, tm: H.H, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32}
  JLit{lk: String, tm: H.H, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32}
  JMat{tm: H.H, s: C.Sp, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32}
  JAny{tm: H.H, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32}
  JLet{bs: List<&2, H.HB>, j: U32, us: Us, fctx: Cx, all: List<&2, H.HB>, cl: H.Cl, s: C.Sp, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32, vx: List<&2, C.Tm>}
  JTele{lhs: Lhs, tel: H.H, xs: List<&2, H.H>, qt: C.Q, ctx: Cx, d: U32, s: C.Sp, us: Us, ys: List<&2, C.Tm>}
  JKind{lhs: Lhs, T: H.H, q: C.Q, k: String, ctx: Cx, d: U32, s: C.Sp}
  JDead{as: List<&2, An>, ctx: Cx}
  JInst{lhs: Lhs, k: String, s: C.Sp, b: Bool, td: W.Td, sp: List<&2, H.H>, ctx: Cx, d: U32}
  JDef{k: String, td: W.Td, z: U32}
  JDefT{j: U32, t: H.H, v: H.H, T: H.H, k: String, n: U32, qs: List<&2, C.Q>, u: Bool, z: U32}
  # a premise's answer dropped of its names (K.quiet), the names before
  FQuiet{rs: Map<&2, Bool>}
  # term_check_kind's catch: its kind's tag, and the state before it
  FKindC{gid: U32, q: C.Q, k: String, s: C.Sp, st: Ks}
  # infer-typ's and infer-all's end
  FTyp{s: C.Sp}
  FAllR{q: C.Q, k: String, d: U32, At: C.Tm, s: C.Sp}
  # infer-min
  FMin1{b: H.H, s: C.Sp, lhs: Lhs, qt: C.Q, ctx: Cx, d: U32}
  FMin2{ac: KV, s: C.Sp}
  # infer-all, its kind checked
  FAll1{q: C.Q, k: String, A: H.H, cl: H.Cl, s: C.Sp, lhs: Lhs, ctx: Cx, d: U32}
  # infer-app: the function's answer; then its type's whnf (none while a
  # ~ argument is pending); then the argument's
  FApp1{x: H.H, s: C.Sp, lhs: Lhs, qt: C.Q, ctx: Cx, d: U32}
  FApp3{fw: Maybe<&2, H.H>, fi: KV, x: H.H, s: C.Sp, lhs: Lhs, qt: C.Q, ctx: Cx, d: U32}
  FApp4{cl: H.Cl, fi: KV, x: H.H, s: C.Sp}
  # infer-adt: the datatype's view; its arity met; its telescope's answer
  FAdt1{k: String, xs: List<&2, H.H>, r: List<&2, String>, s: C.Sp, lhs: Lhs, qt: C.Q, ctx: Cx, d: U32}
  FAdt2{z: Bool, a: KV, k: String, xs: List<&2, H.H>, r: List<&2, String>, s: C.Sp, lhs: Lhs, qt: C.Q, ctx: Cx, d: U32}
  FAdt3{k: String, r: List<&2, String>, s: C.Sp}
  # infer-eql
  FEql1{a: H.H, b: H.H, A: H.H, s: C.Sp, lhs: Lhs, ctx: Cx, d: U32}
  FEql2{b: H.H, A: H.H, s: C.Sp, lhs: Lhs, ctx: Cx, d: U32, Tt: C.Tm}
  FEqlR{s: C.Sp, Tt: C.Tm, at: C.Tm}
  # infer-ann
  FAnn1{x: H.H, A: H.H, lhs: Lhs, qt: C.Q, ctx: Cx, d: U32}
  FAnnR{A: H.H}
  # infer-ref: bad, generic; the instance's name
  FRef2{bad: Bool, gen: Bool, td: W.Td, k: String, s: C.Sp, b: Bool, ctx: Cx, d: U32, sp: List<&2, H.H>, lhs: Lhs}
  FRef3{td: W.Td, k: String, s: C.Sp, b: Bool, ctx: Cx, sp: List<&2, H.H>, lhs: Lhs}
  # check-lam: the goal's whnf (and the book it was read in); its binder's
  # kind checked; the body's answer
  FLam1{tw: H.H, tl: Map<&2, W.Td>, k: String, cl: H.Cl, s: C.Sp, lq: C.Q, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32}
  FLam2{tl: Map<&2, W.Td>, k: String, cl: H.Cl, s: C.Sp, lhs: Lhs, qt: C.Q, ty: H.H, q: C.Q, A: H.H, acl: H.Cl, ctx: Cx, d: U32}
  FLam3{k: String, q: C.Q, s: C.Sp, lhs: Lhs, ty: H.H, ctx: Cx, d: U32}
  # check-ctr: ctr.find's answer; the filled telescope; a premise whose
  # usage is the rule's, ty its node's type
  FCtr1{cf: CF, k: String, xs: List<&2, H.H>, s: C.Sp, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32}
  FCtr2{k: String, xs: List<&2, H.H>, s: C.Sp, lhs: Lhs, qt: C.Q, ty: H.H, ctx: Cx, d: U32}
  FUs{k: String, s: C.Sp, ty: H.H}
  # check-lit's test
  FLit{z: Bool, tm: H.H, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32}
  # check-mat: the goal's whnf; the scrutinee's type's whnf; its view
  FMat1{tw: H.H, tw2: H.H, tl: Map<&2, W.Td>, tm: H.H, s: C.Sp, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32}
  FMat2{aw: H.H, aw2: H.H, tl: Map<&2, W.Td>, tw: H.H, tm: H.H, s: C.Sp, lhs: Lhs, qt: C.Q, ty: H.H, ctx: Cx, d: U32}
  FMat3{tm: H.H, s: C.Sp, tw: H.H, aw: H.H, lhs: Lhs, qt: C.Q, ty: H.H, ctx: Cx, d: U32}
  # a case: its constructor; the filled telescope; the case's goal; the
  # case's answer; the rest's
  FM1{c: Maybe<&2, W.Cr>, rem: List<&2, W.Cr>, mk: String, mh: H.H, mm: H.H, s: C.Sp, tw: H.H, aw: H.H, lhs: Lhs, qt: C.Q, ty: H.H, ctx: Cx, d: U32}
  FM2{c: W.Cr, rem: List<&2, W.Cr>, mk: String, mh: H.H, mm: H.H, s: C.Sp, tw: H.H, aw: H.H, lhs: Lhs, qt: C.Q, ty: H.H, ctx: Cx, d: U32}
  FM3{c: W.Cr, rem: List<&2, W.Cr>, mk: String, mh: H.H, mm: H.H, s: C.Sp, tw: H.H, aw: H.H, lhs: Lhs, qt: C.Q, ty: H.H, ctx: Cx, d: U32}
  FM4{c: W.Cr, rem: List<&2, W.Cr>, mk: String, mm: H.H, s: C.Sp, tw: H.H, aw: H.H, lhs: Lhs, qt: C.Q, ty: H.H, ctx: Cx, d: U32}
  FM6{hc: KV, ty: H.H, mk: String, s: C.Sp}
  # the match's end, ctx_dead's answer
  FDead1{rem: List<&2, W.Cr>, s: C.Sp, lhs: Lhs, ty: H.H, ctx: Cx}
  # check-any, the term's inferred type
  FAny{tm: H.H, lhs: Lhs, ty: H.H, g: U32, ctx: Cx, d: U32}
  # check-let: the body's answer; a binding's value's (kq its kind's
  # quantity); its kind checked
  FLetN{us: Us, all: List<&2, H.HB>, s: C.Sp, lhs: Lhs, ty: H.H, ctx: Cx, d: U32, vx: List<&2, C.Tm>}
  FLetC{kq: C.Q, t: List<&2, H.HB>, j: U32, us: Us, fctx: Cx, all: List<&2, H.HB>, cl: H.Cl, s: C.Sp, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32, k: String, q: C.Q, vx: List<&2, C.Tm>}
  FLetJ{vi: KV, t: List<&2, H.HB>, j: U32, us: Us, fctx: Cx, all: List<&2, H.HB>, cl: H.Cl, s: C.Sp, lhs: Lhs, qt: C.Q, ty: H.H, g: U32, ctx: Cx, d: U32, k: String, q: C.Q, vx: List<&2, C.Tm>}
  # tele_check: the telescope's whnf; the argument's answer
  FTele1{tw: H.H, x: H.H, rest: List<&2, H.H>, lhs: Lhs, qt: C.Q, ctx: Cx, d: U32, s: C.Sp, us: Us, ys: List<&2, C.Tm>}
  FTele2{cl: H.Cl, x: H.H, rest: List<&2, H.H>, lhs: Lhs, qt: C.Q, ctx: Cx, d: U32, s: C.Sp, us: Us, ys: List<&2, C.Tm>}
  # ctx_dead: a binder's type's whnf; its datatype's view
  FDead2{t: H.H, tl: Map<&2, W.Td>, rest: List<&2, An>, ctx: Cx}
  FDead3{rest: List<&2, An>, ctx: Cx}
  # def_check: no ~ binders; the book back as it was
  FDef1{z: Bool, qs: List<&2, C.Q>, k: String, td: W.Td, n: U32}
  FSetTl{tl: Map<&2, W.Td>}
  # ck.go's answer to finish (ck.run): a cold job it handed back, then the
  # jobs ks that wait on it
  JDrive{ks: List<&2, KJ>}

# the jobs that wait on a cold job: ks, then f (innermost first)
def kj.snoc(ks: List<&2, KJ>, f: KJ) -> List<&2, KJ>:
  match ks:
    case Nil{}:
      f <> Nil{}
    case Con{k, t}:
      k <> kj.snoc(t, f)

def kj.cat(ks: List<&2, KJ>, ls: List<&2, KJ>) -> List<&2, KJ>:
  match ks:
    case Nil{}:
      ls
    case Con{k, t}:
      k <> kj.cat(t, ls)


# check-rfl's goal, its whnf in a store of share cells, and (if that is an
# equality) whether its sides compare equal in the same store: the store
# is affine, so the whnf and the comparison take it in turn
type Rf is Data:
  Rf{tw: H.H, ok: Bool}

def rf.tw(r: Rf) -> H.H:
  match r:
    case Rf{tw, ok}:
      tw

def rf.ok(r: Rf) -> Bool:
  match r:
    case Rf{tw, ok}:
      ok

def rfl.at(z: Bool, +w: W.W, +tw: H.H, cm: W.Cm, +d: U32) -> Bool:
  match z:
    case True{}:
      W.compare.cm(True{}, w, cm, h.eql.a(tw), h.eql.b(tw), d)
    case False{}:
      False{}

def rfl.go(+w: W.W, r: W.Cx, +d: U32) -> Rf:
  match r:
    case W.Cx{+tw, cm}:
      Rf{tw, rfl.at(h.is_eql(tw), w, tw, cm, d)}


# The state by hand (R2): what ck.go's rules read and write between their
# premises, on the state itself, no closure
# ---------------------------------------------------------------------

# an elaborated node's type, in its share cell (K.ref)
def ks.ref(h: H.H, st: Ks) -> Ks:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      Ks{tl, ct, tp, rs.of(h, rs), g, fs, hols, el}

# an elaborated Ref or ADT node's name (K.refk)
def ks.refk(k: String, st: Ks) -> Ks:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, el}:
      Ks{tl, ct, tp, rs.put(rs, k), g, fs, hols, el}

def kv.h(v: KV) -> H.H:
  match v:
    case VH{h}:
      h
    case _:
      H.HHol{"bendbis: kv.h", C.NoSp{}}

def kv.s(v: KV) -> Us:
  match v:
    case VS{us}:
      us
    case _:
      UsTip{}

def kr.h(r: KR<H.H>) -> KR<KV>:
  match r:
    case KOk{h, st}:
      KOk{VH{h}, st}
    case KErr{e}:
      KErr{e}

# Elaboration (W.Dn)
# ------------------
# bend.ts's Infer(tm, ty) and Check(tm, ty): the node tm annotated with its
# type, Ann(tm, Var("_", -1, ty)); here ty goes in a fresh carrier (W.Car)
# and, as before, in its share cell (ks.ref)

type Ka is Data:
  Ka{t: C.Tm, st: Ks}

def car.var(+n: U32) -> C.Tm:
  C.TVar{"_", (W.CAR() + n : U32), C.NoSp{}}

def ks.ann(x: C.Tm, +ty: H.H, st: Ks) -> Ka:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, W.El{+n, cs}}:
      Ka{C.TAnn{x, car.var(n), C.NoSp{}}, Ks{tl, ct, tp, rs.of(ty, rs), g, fs, hols, W.El{(n + 1 : U32), W.Car{n, ty} <> cs}}}
    case Ks{tl, ct, tp, rs, g, fs, hols, W.ElOff{}}:
      Ka{x, Ks{tl, ct, tp, rs.of(ty, rs), g, fs, hols, W.ElOff{}}}

# a Check's answer, its node annotated
def ka.u(us: Us, es: Es, a: Ka) -> KR<KV>:
  match a:
    case Ka{t, st}:
      KOk{VU{us, es, t}, st}

# an Infer's
def ka.i(ty: H.H, us: Us, x: U32, es: Es, a: Ka) -> KR<KV>:
  match a:
    case Ka{t, st}:
      KOk{VI{ty, us, x, es, t}, st}

# the elaborated term of an answer, and of a telescope's arguments
def kv.t(v: KV) -> C.Tm:
  match v:
    case VI{ty, us, x, es, t}:
      t
    case VU{us, es, t}:
      t
    case _:
      C.THol{"bendbis: kv.t", C.NoSp{}}

def kv.xs(v: KV) -> List<&2, C.Tm>:
  match v:
    case VT{us, ret, xs}:
      xs
    case _:
      Nil{}

# a variable, a literal, as the terms they elaborate to
def var.tm(h: H.H) -> C.Tm:
  match h:
    case H.HVar{k, i, s}:
      C.TVar{k, i, s}
    case H.HVal{k, i, s, v}:
      C.TVar{k, i, s}
    case _:
      C.THol{"bendbis: var.tm", C.NoSp{}}

def lit.tm(h: H.H) -> C.Tm:
  match h:
    case H.HNat{v, s}:
      C.TNat{v, s}
    case H.HU32{v, s}:
      C.TU32{v, s}
    case H.HF32{v, s}:
      C.TF32{v, s}
    case H.HStr{v, s}:
      C.TStr{v, s}
    case _:
      C.THol{"bendbis: lit.tm", C.NoSp{}}

# a Let's bindings: its binders at d, d + 1, .., their values' terms
def let.bnds(bs: List<&2, H.HB>, +d: U32, vs: List<&2, C.Tm>) -> List<&2, C.Bnd>:
  match bs vs:
    case Con{H.HB{k, i, q, v}, t} Con{x, r}:
      C.Bnd{k, d, q, x} <> let.bnds(t, (d + 1 : U32), r)
    case _ _:
      Nil{}

# def_check's carriers: none before a def's check, its own after it
def el.swap(cs: List<&2, W.Car>, st: Ks) -> KR<List<&2, W.Car>>:
  match st:
    case Ks{tl, ct, tp, rs, g, fs, hols, W.El{n, c0}}:
      KOk{c0, Ks{tl, ct, tp, rs, g, fs, hols, W.El{n, cs}}}
    case Ks{tl, ct, tp, rs, g, fs, hols, W.ElOff{}}:
      KOk{Nil{}, Ks{tl, ct, tp, rs, g, fs, hols, W.ElOff{}}}

def K.el_swap(cs: List<&2, W.Car>) -> K(List<&2, W.Car>):
  st => el.swap(cs, st)

def ka.k(a: Ka) -> KR<C.Tm>:
  match a:
    case Ka{t, st}:
      KOk{t, st}

# ks.ann in the monad
def K.ann(x: C.Tm, ty: H.H) -> K(C.Tm):
  st => ka.k(ks.ann(x, ty, st))

# check-mat's answer when its rest is done: the rest's node (an Efq) first,
# then the match's
def ka.mat(mk: String, ht: C.Tm, a: Ka, s: C.Sp, ty: H.H, us: Us) -> KR<KV>:
  match a:
    case Ka{mt, st}:
      ka.u(us, EsNo{}, ks.ann(C.TMat{mk, ht, mt, s}, ty, st))

# infer-var, its binder found (or not)
def ivar.go(a: Maybe<&2, An>, +tm: H.H, +i: U32, qt: C.Q, ctx: Cx, +dn: String, st: Ks) -> KR<KV>:
  match a:
    case None{}:
      K.err(KV, ctx, ExS{"a bound variable"}, Some{ExH{tm}}, H.h.s(tm), Some{dn}, None{}, 0, st)
    case Some{An{q, k, +A}}:
      ka.i(A, us.one(i, qt), 0, EsNo{}, ks.ann(var.tm(tm), A, st))

# infer-ref's end: a family head errs, else the ref (k, or its instance o)
def iret.ok(+o: String, +x: U32, +s: C.Sp, +b: Bool, st: Ks) -> KR<KV>:
  match st:
    case Ks{+tl, ct, tp, rs, g, fs, hols, el}:
      +A = td.T(W.td.get(tl, o))
      ka.i(A, UsTip{}, x, EsRef{o}, ks.ann(C.TRef{o, s, b}, A, Ks{tl, ct, tp, rs.put(rs, o), g, fs, hols, el}))

def iret.at(z: Bool, +o: String, +x: U32, +k: String, +s: C.Sp, +b: Bool, ctx: Cx, +dn: String, st: Ks) -> KR<KV>:
  match z:
    case True{}:
      K.err(KV, ctx, ExS{"a family instance (write " ++ S.name.key(k) ++ "<..>)"}, Some{ExH{H.HRef{k, s, b}}}, s, Some{dn}, None{}, 0, st)
    case False{}:
      iret.ok(o, x, s, b, st)

def iret.go(+o: String, +x: U32, +td: W.Td, +k: String, +s: C.Sp, +b: Bool, ctx: Cx, +dn: String, st: Ks) -> KR<KV>:
  iret.at(Bool.and(td.is_adt(td), U32.is_gt(W.td.n(td), 0)), o, x, k, s, b, ctx, dn, st)

# infer-ref's descent failed: the error, on the state given (no closure
# applied, so the checker stays fork-free, DESIGN.md R3)
def iref3.fail(r: KR<S.Fl>, +o: String, +xs: List<&2, H.H>, +s: C.Sp, +ctx: Cx, +lhs: Lhs) -> KR<KV>:
  match r:
    case KOk{+fl, st}:
      +bnd : List<&2, String> = cx.scope(ctx)
      +n : U32 = U32.from_nat(List.length(&2, String, bnd))
      +rb : List<&2, String> = List.reverse(&2, String, bnd)
      +exp : String = "a call smaller than " ++ S.term.show(fl, low(lhs.t(lhs), n), 0, rb) ++ " (arguments are read left to right: each passed unchanged until one shrinks)"
      K.err(KV, ctx, ExS{exp}, Some{ExS{S.term.show(fl, low(hs.apply(H.HRef{o, s, False{}}, xs), n), 0, rb)}}, s, Some{lhs.dn(lhs)}, None{}, 0, st)
    case KErr{e}:
      KErr{e}

# infer-ref's descent, at a self-call (o is the def being checked)
def iref3.desc(z: Bool, +o: String, +x: U32, +xs: List<&2, H.H>, +td: W.Td, +k: String, +s: C.Sp, +b: Bool, +ctx: Cx, +lhs: Lhs, st: Ks) -> KR<KV>:
  match z:
    case True{}:
      iret.go(o, x, td, k, s, b, ctx, lhs.dn(lhs), st)
    case False{}:
      iref3.fail(K.fl.go(s, st), o, xs, s, ctx, lhs)

def iref3.at(z: Bool, +o: String, +x: U32, +xs: List<&2, H.H>, +td: W.Td, +k: String, +s: C.Sp, +b: Bool, +ctx: Cx, +lhs: Lhs, st: Ks) -> KR<KV>:
  match z:
    case True{}:
      iref3.desc(cm.is_lt(desc.cols(lhs.qs(lhs), xs, h.args(lhs.t(lhs)))), o, x, xs, td, k, s, b, ctx, lhs, st)
    case False{}:
      iret.go(o, x, td, k, s, b, ctx, lhs.dn(lhs), st)

def iref3.go(+o: String, +x: U32, +xs: List<&2, H.H>, +td: W.Td, +k: String, +s: C.Sp, +b: Bool, +ctx: Cx, +lhs: Lhs, st: Ks) -> KR<KV>:
  iref3.at(Bool.and(String.eq(o, lhs.dn(lhs)), Bool.not(lhs.u(lhs))), o, x, xs, td, k, s, b, ctx, lhs, st)

# uses_close's usage: i's mark dropped, if it had one
def uses.close.ok(o: Maybe<&2, C.Q>, us: Us, +i: U32) -> Us:
  match o:
    case None{}:
      us
    case Some{u}:
      us.set(us, i, C.QN{})

# its answer: the usage (VS), or (check-lam's, check-let's end: fin, the
# rule's type) the rule's own, ty in its share cell
def uses.close.fin(fin: Maybe<&2, H.H>, x: C.Tm, u: Us, st: Ks) -> KR<KV>:
  match fin:
    case None{}:
      KOk{VS{u}, st}
    case Some{ty}:
      ka.u(u, EsNo{}, ks.ann(x, ty, st))

def uses.close.at2(z: Bool, +o: Maybe<&2, C.Q>, +us: Us, +ctx: Cx, +i: U32, +k: String, +q: C.Q, +s: C.Sp, +dn: String, fin: Maybe<&2, H.H>, x: C.Tm, st: Ks) -> KR<KV>:
  match z:
    case True{}:
      uses.close.fin(fin, x, uses.close.ok(o, us, i), st)
    case False{}:
      +u = Maybe.default(&2, C.Q, o, C.QN{})
      K.err(KV, ctx, ExS{C.q.show(q) ++ k}, Some{ExS{Bool.pick(String, C.q.is_many(u), k ++ " (consumed more than once)", C.q.show(u) ++ k)}}, s, Some{dn}, None{}, 0, st)

# uses_close (x: check-lam's node, for its answer)
def uses.close.go(+ctx: Cx, +us: Us, +i: U32, +k: String, +q: C.Q, +s: C.Sp, +dn: String, fin: Maybe<&2, H.H>, x: C.Tm, st: Ks) -> KR<KV>:
  +o = us.get(us, i)
  uses.close.at2(W.q.eq(C.q.join(Maybe.default(&2, C.Q, o, C.QN{}), q), q), o, us, ctx, i, k, q, s, dn, fin, x, st)

# check-let's closes, binder by binder, then the rule's end (us0 the
# values' usage, ty the rule's type, x its node)
def uses.closes.go(bs: List<&2, H.HB>, r: KR<KV>, +ctx: Cx, +d: U32, +s: C.Sp, +dn: String, us0: Us, +ty: H.H, x: C.Tm) -> KR<KV>:
  match bs r:
    case _ KErr{e}:
      KErr{e}
    case Nil{} KOk{u, st}:
      ka.u(us.add(us0, kv.s(u)), EsNo{}, ks.ann(x, ty, st))
    case Con{H.HB{k, i, q, v}, t} KOk{u, st}:
      uses.closes.go(t, uses.close.go(ctx, kv.s(u), d, k, q, s, dn, None{}, C.TQnt{C.NoSp{}}, st), ctx, (d + 1 : U32), s, dn, us0, ty, x)

# check-any's end: the inferred type compared with the goal
def ck.any.at(z: Bool, +xi: KV, +tm: H.H, +lhs: Lhs, +ty: H.H, +g: U32, +ctx: Cx, +tl: Map<&2, W.Td>, st: Ks) -> KR<KV>:
  match z:
    case True{}:
      KOk{VU{kv.us(xi), kv.es(xi), kv.t(xi)}, st}
    case False{}:
      K.err(KV, ctx, ExH{ty}, Some{ExH{kv.ty(xi)}}, H.h.s(tm), Some{lhs.dn(lhs)}, any.note(W.W{tl, tl, False{}}, tl, kv.es(xi), kv.ty(xi), ty, tm), g, st)

# infer-app: the function type's whnf, none while a ~ argument is pending
def app.fw(z: Bool, +fi: KV, +tl: Map<&2, W.Td>) -> Maybe<&2, H.H>:
  match z:
    case True{}:
      None{}
    case False{}:
      Some{W.wnf(W.W{tl, tl, False{}}, kv.ty(fi))}

# a case's goal: the motive at the constructor, or (with fields) its first
# field's binder, the rest in a ClMat
def gl.ca(r: KR<H.H>, +tq: C.Q, +tcl: H.Cl, +n: U32, +mk: String, +s: C.Sp) -> KR<KV>:
  match r:
    case KOk{+ca, st}:
      KOk{VH{H.HAll{W.c.dem(h.all.q(ca), tq), h.all.k(ca), h.all.i(ca), h.all.A(ca), H.ClMat{tq, tcl, h.all.cl(ca), (n - 1 : U32), Nil{}, mk, s}, s}}, st}
    case KErr{e}:
      KErr{e}

def gl.go(z: Bool, +tel: H.H, +tl: Map<&2, W.Td>, +tq: C.Q, +tcl: H.Cl, +n: U32, +mk: String, +s: C.Sp, +ctx: Cx, +dn: String, st: Ks) -> KR<KV>:
  match z:
    case True{}:
      KOk{VH{W.apc(tl, tcl, H.HCtr{mk, Nil{}, s})}, st}
    case False{}:
      gl.ca(khead.go(tel, ctx, Some{dn}, s, st), tq, tcl, n, mk, s)

# check-lit's test: the goal a datatype of lk's name, unrefined, built in
def lit.ok(+tw: H.H, +lk: String, +tl: Map<&2, W.Td>) -> Bool:
  Bool.and(Bool.and(h.is_adt(tw), String.eq(h.adt.k(tw), lk)), Bool.and(List.is_empty(&2, String, h.adt.r(tw)), td.b(W.td.get(tl, lk))))

# a case's rest's goal: the motive over the datatype, c refined away
def mat.gol(+tw: H.H, +aw: H.H, +c: W.Cr, +s: C.Sp) -> H.H:
  H.HAll{h.all.q(tw), h.all.k(tw), h.all.i(tw), H.HAdt{h.adt.k(aw), h.adt.x(aw), List.append(&2, String, h.adt.r(aw), [cr.k(c)]), s}, h.all.cl(tw), s}


# The checker: a job (or a frame) on the value before it, the state passed
# by hand. A rule's premise is a call to ck.go whose answer is the third
# argument of the call on the rule's next frame; Ks{+tl, k1, .., k6} reads
# the book and passes the state on as it was.
def ck.go(+fuel: Nat, j: KJ, kr: KR<KV>) -> KR<KV>:
  match fuel j kr:
    case 0n _ KErr{e}:
      KErr{e}
    case 0n _ KOk{_, st}:
      K.raw(KV, "bendbis: the checker ran out of fuel", st)

    # term_check_kind's catch: a miss, in the state before the premise
    case 1n+p FKindC{+gid, q, k, s, st0} KErr{e}:
      kind.fix(e, gid, q, k, s)

    # an error passes the frame
    case 1n+p _ KErr{e}:
      KErr{e}

    # a cold job handed back (VCold): this one waits on it too
    case 1n+p f KOk{VCold{cj, ks}, st}:
      KOk{VCold{cj, kj.snoc(ks, f)}, st}
    # ck.run's own job, never ck.go's
    case 1n+p JDrive{ks} KOk{_, st}:
      K.raw(KV, "bendbis: a JDrive in ck.go", st)

    case 1n+p FKindC{gid, q, k, s, st0} KOk{v, st}:
      KOk{v, st}

    case 1n+p FQuiet{rs0} KOk{v, Ks{tl, ct, tp, rs, g, fs, hols, el}}:
      KOk{v, Ks{tl, ct, tp, rs0, g, fs, hols, el}}

    # term_infer (a job's term matched in the case: a match on it after the
    # value before it would be on an earlier binder)
    # infer-var
    case 1n+p JInf{+lhs, H.HVar{+k, +i, +s}, +qt, +ctx, d, sp} KOk{_, st}:
      ivar.go(cx.get(ctx, i), H.HVar{k, i, s}, i, qt, ctx, lhs.dn(lhs), st)
    case 1n+p JInf{+lhs, H.HVal{+k, +i, +s, +v}, +qt, +ctx, d, sp} KOk{_, st}:
      ivar.go(cx.get(ctx, i), H.HVal{k, i, s, v}, i, qt, ctx, lhs.dn(lhs), st)
    # infer-ref
    case 1n+p JInf{+lhs, H.HRef{+k, +s, +b}, +qt, +ctx, +d, +sp} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, JIRef{W.td.get(tl, k), k, s, b, qt, ctx, d, sp, lhs}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    # infer-typ
    case 1n+p JInf{+lhs, H.HTyp{g, +s}, +qt, +ctx, +d, sp} KOk{_, st}:
      ck.go(p, FTyp{s}, ck.go(p, JChk{lhs, g, C.QN{}, H.HQnt{s}, 0, ctx, d}, KOk{VN{}, st}))
    # infer-qnt
    case 1n+p JInf{lhs, H.HQnt{+s}, qt, ctx, d, sp} KOk{_, st}:
      ka.i(HTYPE(s), UsTip{}, 0, EsNo{}, ks.ann(C.TQnt{s}, HTYPE(s), st))
    case 1n+p JInf{lhs, H.HQua{q, +s}, qt, ctx, d, sp} KOk{_, st}:
      ka.i(H.HQnt{s}, UsTip{}, 0, EsNo{}, ks.ann(C.TQua{q, s}, H.HQnt{s}, st))
    # infer-min
    case 1n+p JInf{+lhs, H.HMin{a, b, +s}, +qt, +ctx, +d, sp} KOk{_, st}:
      ck.go(p, FMin1{b, s, lhs, qt, ctx, d}, ck.go(p, JChk{lhs, a, qt, H.HQnt{s}, 0, ctx, d}, KOk{VN{}, st}))
    # infer-all
    case 1n+p JInf{+lhs, H.HAll{+q, +k, i, +A, +cl, +s}, qt, +ctx, +d, sp} KOk{_, st}:
      ck.go(p, FAll1{q, k, A, cl, s, lhs, ctx, d}, ck.go(p, JKind{lhs, A, q, k, ctx, d, C.sp.or(H.h.s(A), s)}, KOk{VN{}, st}))
    # infer-app
    case 1n+p JInf{+lhs, H.HApp{f, +x, +s}, +qt, +ctx, +d, +sp} KOk{_, st}:
      ck.go(p, FApp1{x, s, lhs, qt, ctx, d}, ck.go(p, JInf{lhs, f, qt, ctx, d, x <> sp}, KOk{VN{}, st}))
    # infer-adt
    case 1n+p JInf{+lhs, H.HAdt{+k, +xs, +r, +s}, +qt, +ctx, +d, sp} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FAdt1{k, xs, r, s, lhs, qt, ctx, d}, kadt.at(W.td.get(tl, k), k, r, s, ctx, Some{lhs.dn(lhs)}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}))
    # infer-eql
    case 1n+p JInf{+lhs, H.HEql{a, b, +A, +s}, qt, +ctx, +d, sp} KOk{_, st}:
      ck.go(p, FEql1{a, b, A, s, lhs, ctx, d}, ck.go(p, JChk{lhs, A, C.QN{}, HTYPE(s), 0, ctx, d}, KOk{VN{}, st}))
    # infer-ann
    case 1n+p JInf{+lhs, H.HAnn{x, +A, +s}, +qt, +ctx, +d, sp} KOk{_, Ks{tl, k1, k2, +k3, k4, k5, k6, k7}}:
      ck.go(p, FAnn1{x, A, lhs, qt, ctx, d}, ck.go(p, FQuiet{k3}, ck.go(p, JChk{lhs, A, C.QN{}, HTYPE(s), 0, ctx, d}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})))
    # infer-err
    case 1n+p JInf{+lhs, t, qt, +ctx, d, sp} KOk{_, Ks{tl, +k1, k2, k3, k4, k5, k6, k7}}:
      ierr(t, k1, ctx, lhs.dn(lhs), Ks{tl, k1, k2, k3, k4, k5, k6, k7})

    case 1n+p FTyp{+s} KOk{gc, st}:
      ka.i(HTYPE(s), UsTip{}, 0, EsNo{}, ks.ann(C.TTyp{kv.t(gc), s}, HTYPE(s), st))
    case 1n+p FAllR{q, k, d, At, +s} KOk{bc, st}:
      ka.i(HTYPE(s), UsTip{}, 0, EsNo{}, ks.ann(C.TAll{q, k, d, At, kv.t(bc), s}, HTYPE(s), st))

    case 1n+p FMin1{b, +s, +lhs, +qt, +ctx, +d} KOk{ac, st}:
      ck.go(p, FMin2{ac, s}, ck.go(p, JChk{lhs, b, qt, H.HQnt{s}, 0, ctx, d}, KOk{VN{}, st}))
    case 1n+p FMin2{+ac, +s} KOk{+bc, st}:
      ka.i(H.HQnt{s}, us.add(kv.us(ac), kv.us(bc)), 0, EsNo{}, ks.ann(C.TMin{kv.t(ac), kv.t(bc), s}, H.HQnt{s}, st))

    case 1n+p FAll1{+q, +k, +A, +cl, +s, +lhs, +ctx, +d} KOk{ac, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FAllR{q, k, d, kv.t(ac), s}, ck.go(p, JChk{lhs, W.apc(tl, cl, H.HVar{k, d, C.NoSp{}}), C.QN{}, HTYPE(s), 0, cx.set(ctx, d, An{q, k, A}), (d + 1 : U32)}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}}))

    case 1n+p FApp1{+x, +s, +lhs, +qt, +ctx, +d} KOk{+fi, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FApp3{app.fw(U32.is_gt(kv.x(fi), 0), fi, tl), fi, x, s, lhs, qt, ctx, d}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    case 1n+p FApp3{None{}, +fi, x, s, lhs, qt, ctx, d} KOk{_, st}:
      KOk{VI{kv.ty(fi), kv.us(fi), (kv.x(fi) - 1 : U32), kv.es(fi), kv.t(fi)}, st}
    case 1n+p FApp3{Some{H.HAll{aq, ak, ai, aA, acl, asp}}, +fi, +x, +s, +lhs, +qt, +ctx, +d} KOk{_, st}:
      ck.go(p, FApp4{acl, fi, x, s}, ck.go(p, JChk{lhs, x, C.q.dem(aq, qt), aA, 0, ctx, d}, KOk{VN{}, st}))
    case 1n+p FApp3{_, +fi, x, +s, +lhs, qt, +ctx, d} KOk{_, st}:
      K.err(KV, ctx, ExS{"a function type"}, Some{ExH{kv.ty(fi)}}, s, Some{lhs.dn(lhs)}, None{}, 0, st)
    case 1n+p FApp4{acl, +fi, +x, s} KOk{+xc, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      +B = W.apc(tl, acl, x)
      ka.i(B, us.add(kv.us(fi), kv.us(xc)), 0, es.app(kv.es(fi)), ks.ann(C.TApp{kv.t(fi), kv.t(xc), s}, B, Ks{tl, k1, k2, k3, k4, k5, k6, k7}))

    case 1n+p FAdt1{+k, +xs, +r, +s, +lhs, +qt, +ctx, +d} KOk{+a, st}:
      ck.go(p, FAdt2{U32.is_eq(hs.len(xs), kv.n(a)), a, k, xs, r, s, lhs, qt, ctx, d}, KOk{VN{}, st})
    case 1n+p FAdt2{True{}, +a, +k, +xs, r, +s, +lhs, +qt, +ctx, +d} KOk{_, st}:
      ck.go(p, FAdt3{k, r, s}, ck.go(p, JTele{lhs, kv.T(a), xs, qt, ctx, d, s, UsTip{}, Nil{}}, KOk{VN{}, st}))
    case 1n+p FAdt2{False{}, +a, +k, +xs, +r, +s, +lhs, qt, +ctx, d} KOk{_, st}:
      +n = kv.n(a)
      K.err(KV, ctx, ExS{S.name.key(k) ++ " with " ++ U32.show(n) ++ Bool.pick(String, U32.is_eq(n, 1), " parameter", " parameters")}, Some{ExH{H.HAdt{k, xs, r, s}}}, s, Some{lhs.dn(lhs)}, None{}, 0, st)
    case 1n+p FAdt3{+k, r, s} KOk{+tc, st}:
      +ret = kv.ret(tc)
      ka.i(ret, kv.us(tc), 0, EsNo{}, ks.ann(C.TAdt{k, kv.xs(tc), r, s}, ret, ks.refk(k, st)))

    case 1n+p FEql1{a, b, +A, +s, +lhs, +ctx, +d} KOk{Tc, st}:
      ck.go(p, FEql2{b, A, s, lhs, ctx, d, kv.t(Tc)}, ck.go(p, JChk{lhs, a, C.QN{}, A, 0, ctx, d}, KOk{VN{}, st}))
    case 1n+p FEql2{b, +A, +s, +lhs, +ctx, +d, Tt} KOk{ac, st}:
      ck.go(p, FEqlR{s, Tt, kv.t(ac)}, ck.go(p, JChk{lhs, b, C.QN{}, A, 0, ctx, d}, KOk{VN{}, st}))
    case 1n+p FEqlR{+s, Tt, at} KOk{bc, st}:
      ka.i(H.HTyp{H.HQua{C.QM{}, C.NoSp{}}, s}, UsTip{}, 0, EsNo{}, ks.ann(C.TEql{at, kv.t(bc), Tt, s}, H.HTyp{H.HQua{C.QM{}, C.NoSp{}}, s}, st))

    case 1n+p FAnn1{x, +A, +lhs, +qt, +ctx, +d} KOk{_, st}:
      ck.go(p, FAnnR{A}, ck.go(p, JChk{lhs, x, qt, A, 0, ctx, d}, KOk{VN{}, st}))
    case 1n+p FAnnR{A} KOk{+xc, st}:
      KOk{VI{A, kv.us(xc), 0, kv.es(xc), kv.t(xc)}, st}

    # infer-ref, k's entry read
    case 1n+p JIRef{W.TdNo{}, +k, +s, +b, qt, +ctx, d, sp, +lhs} KOk{_, st}:
      KOk{VCold{JIRef{W.TdNo{}, k, s, b, qt, ctx, d, sp, lhs}, Nil{}}, st}
    case 1n+p JIRef{+td, +k, +s, +b, C.QN{}, +ctx, d, sp, +lhs} KOk{_, st}:
      iret.go(k, 0, td, k, s, b, ctx, lhs.dn(lhs), st)
    case 1n+p JIRef{+td, +k, +s, +b, qt, +ctx, +d, +sp, +lhs} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      +gen = ref.gen(U32.is_gt(td.x(td), 0), tl, lhs.dn(lhs))
      ck.go(p, FRef2{ref.bad(td.bodiless(td), td.b(td), lhs.u(lhs), gen, k, lhs.dn(lhs)), gen, td, k, s, b, ctx, d, sp, lhs}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    case 1n+p FRef2{True{}, gen, td, +k, +s, +b, +ctx, d, sp, +lhs} KOk{_, st}:
      K.err(KV, ctx, ExS{"a def whose body is implemented before the def is used (defs are checked in file order, and an unfilled law has none)"}, Some{ExH{H.HRef{k, s, b}}}, s, Some{lhs.dn(lhs)}, None{}, 0, st)
    case 1n+p FRef2{False{}, True{}, +td, +k, +s, +b, +ctx, +d, +sp, +lhs} KOk{_, st}:
      ck.go(p, FRef3{td, k, s, b, ctx, sp, lhs}, ck.go(p, JInst{lhs, k, s, b, td, sp, ctx, d}, KOk{VN{}, st}))
    case 1n+p FRef2{False{}, False{}, +td, +k, +s, +b, +ctx, d, +sp, +lhs} KOk{_, st}:
      iref3.go(k, 0, sp, td, k, s, b, ctx, lhs, st)
    case 1n+p FRef3{+td, +k, +s, +b, +ctx, +sp, +lhs} KOk{o, st}:
      iref3.go(kv.k(o), td.x(td), hs.drop(sp, td.x(td)), td, k, s, b, ctx, lhs, st)

    # term_check (the term matched in the case, as term_infer)
    # check-lam
    case 1n+p JChk{+lhs, H.HLam{+k, i, +cl, +s, lq}, +qt, +ty, +g, +ctx, +d} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FLam1{W.wnf(W.W{tl, tl, False{}}, ty), tl, k, cl, s, lq, lhs, qt, ty, g, ctx, d}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    # check-let
    case 1n+p JChk{+lhs, H.HLet{+bs, +cl, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, JLet{bs, 0, UsTip{}, ctx, bs, cl, s, lhs, qt, ty, g, ctx, d, Nil{}}, KOk{VN{}, st})
    # check-ctr (its success path at once, ctr.find; else its reads again)
    case 1n+p JChk{+lhs, H.HCtr{+k, +xs, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FCtr1{ctr.find(tl, ty, k, hs.len(xs)), k, xs, s, lhs, qt, ty, g, ctx, d}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    # check-lit
    case 1n+p JChk{+lhs, H.HNat{+v, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, JLit{"Nat", H.HNat{v, s}, lhs, qt, ty, g, ctx, d}, KOk{VN{}, st})
    case 1n+p JChk{+lhs, H.HU32{+v, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, JLit{"U32", H.HU32{v, s}, lhs, qt, ty, g, ctx, d}, KOk{VN{}, st})
    case 1n+p JChk{+lhs, H.HF32{+v, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, JLit{"F32", H.HF32{v, s}, lhs, qt, ty, g, ctx, d}, KOk{VN{}, st})
    case 1n+p JChk{+lhs, H.HStr{+v, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, JLit{"String", H.HStr{v, s}, lhs, qt, ty, g, ctx, d}, KOk{VN{}, st})
    # check-mat, check-efq
    case 1n+p JChk{+lhs, H.HMat{+k, +h, +m, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, JMat{H.HMat{k, h, m, s}, s, lhs, qt, ty, g, ctx, d}, KOk{VN{}, st})
    case 1n+p JChk{+lhs, H.HEfq{+s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, JMat{H.HEfq{s}, s, lhs, qt, ty, g, ctx, d}, KOk{VN{}, st})
    # check-rfl
    # (the goal's whnf and the comparison in one store of share cells:
    # its lets' cells are the ones the comparison links; they reach
    # no other evaluation, only the error, which reads them raw)
    case 1n+p JChk{+lhs, H.HRfl{+s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      KOk{VCold{JChk{lhs, H.HRfl{s}, qt, ty, g, ctx, d}, Nil{}}, st}
    # check-hol
    case 1n+p JChk{+lhs, H.HHol{+k, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      KOk{VCold{JChk{lhs, H.HHol{k, s}, qt, ty, g, ctx, d}, Nil{}}, st}
    # check-rwt
    case 1n+p JChk{+lhs, H.HRwt{+e, +pm, +f, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      KOk{VCold{JChk{lhs, H.HRwt{e, pm, f, s}, qt, ty, g, ctx, d}, Nil{}}, st}
    # check-any
    case 1n+p JChk{+lhs, +t, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, FAny{t, lhs, ty, g, ctx, d}, ck.go(p, JInf{lhs, t, qt, ctx, d, Nil{}}, KOk{VN{}, st}))

    # a + binder at a lone one: its kind checked, as many
    case 1n+p FLam1{H.HAll{C.QL{}, ak, ai, +aA, +acl, asp}, +tl0, +k, +cl, +s, C.QM{}, +lhs, +qt, +ty, g, +ctx, +d} KOk{_, Ks{tl, k1, k2, +k3, k4, k5, k6, k7}}:
      ck.go(p, FLam2{tl0, k, cl, s, lhs, qt, ty, C.QM{}, aA, acl, ctx, d}, ck.go(p, FQuiet{k3}, ck.go(p, JKind{lhs, aA, C.QM{}, k, ctx, d, s}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})))
    case 1n+p FLam1{H.HAll{+aq, ak, ai, +aA, +acl, asp}, +tl0, +k, +cl, +s, lq, +lhs, +qt, +ty, g, +ctx, +d} KOk{_, st}:
      ck.go(p, FLam3{k, aq, s, lhs, ty, ctx, d}, ck.go(p, JChk{lhs.step(lhs, H.HVar{k, d, C.NoSp{}}), W.apc(tl0, cl, H.HVar{k, d, C.NoSp{}}), qt, W.apc(tl0, acl, H.HVar{k, d, C.NoSp{}}), 0, cx.set(ctx, d, An{aq, k, aA}), (d + 1 : U32)}, KOk{VN{}, st}))
    case 1n+p FLam1{_, tl0, k, cl, +s, lq, +lhs, qt, +ty, +g, +ctx, d} KOk{_, st}:
      K.err(KV, ctx, ExH{ty}, Some{ExS{"non-inferrable term"}}, s, Some{lhs.dn(lhs)}, None{}, g, st)
    case 1n+p FLam2{+tl0, +k, +cl, +s, +lhs, +qt, +ty, +q, +aA, +acl, +ctx, +d} KOk{_, st}:
      ck.go(p, FLam3{k, q, s, lhs, ty, ctx, d}, ck.go(p, JChk{lhs.step(lhs, H.HVar{k, d, C.NoSp{}}), W.apc(tl0, cl, H.HVar{k, d, C.NoSp{}}), qt, W.apc(tl0, acl, H.HVar{k, d, C.NoSp{}}), 0, cx.set(ctx, d, An{q, k, aA}), (d + 1 : U32)}, KOk{VN{}, st}))
    case 1n+p FLam3{+k, +q, +s, +lhs, +ty, +ctx, +d} KOk{+fc, st}:
      uses.close.go(ctx, kv.us(fc), d, k, q, s, lhs.dn(lhs), Some{ty}, C.TLam{k, d, kv.t(fc), s, C.QL{}}, st)

    case 1n+p FCtr1{CfOk{cxs, cT}, +k, +xs, +s, +lhs, +qt, +ty, g, +ctx, +d} KOk{_, st}:
      ck.go(p, FCtr2{k, xs, s, lhs, qt, ty, ctx, d}, kr.h(kfill.go(cxs, KOk{cT, st}, ctx, Some{lhs.dn(lhs)}, s)))
    case 1n+p FCtr1{CfNo{}, +k, +xs, +s, +lhs, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      KOk{VCold{FCtr1{CfNo{}, k, xs, s, lhs, qt, ty, g, ctx, d}, Nil{}}, st}
    case 1n+p FCtr2{k, xs, +s, +lhs, +qt, +ty, +ctx, +d} KOk{tel, st}:
      ck.go(p, FUs{k, s, ty}, ck.go(p, JTele{lhs, kv.h(tel), xs, qt, ctx, d, s, UsTip{}, Nil{}}, KOk{VN{}, st}))
    case 1n+p FUs{k, s, +ty} KOk{+tc, st}:
      ka.u(kv.us(tc), EsNo{}, ks.ann(C.TCtr{k, kv.xs(tc), s}, ty, st))

    case 1n+p JLit{+lk, +tm, +lhs, +qt, +ty, +g, +ctx, +d} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FLit{lit.ok(W.wnf(W.W{tl, tl, False{}}, ty), lk, tl), tm, lhs, qt, ty, g, ctx, d}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    case 1n+p FLit{True{}, tm, lhs, qt, +ty, g, ctx, d} KOk{_, st}:
      ka.u(UsTip{}, EsNo{}, ks.ann(lit.tm(tm), ty, st))
    case 1n+p FLit{False{}, +tm, +lhs, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, JChk{lhs, W.lit_step(tm), qt, ty, g, ctx, d}, KOk{VN{}, st})

    # (the goal's whnf twice: one matched, one kept whole)
    case 1n+p JMat{+tm, +s, +lhs, +qt, +ty, +g, +ctx, +d} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      +tw = W.wnf(W.W{tl, tl, False{}}, ty)
      ck.go(p, FMat1{tw, tw, tl, tm, s, lhs, qt, ty, g, ctx, d}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    # a - scrutinee in a live region
    case 1n+p FMat1{H.HAll{C.QN{}, ak, ai, aA, acl, asp}, tw, tl0, tm, +s, +lhs, C.QL{}, ty, g, +ctx, d} KOk{_, st}:
      K.err(KV, ctx, ExS{"a live scrutinee (a - scrutinee matches only in a dead region)"}, None{}, s, Some{lhs.dn(lhs)}, None{}, 0, st)
    case 1n+p FMat1{H.HAll{C.QN{}, ak, ai, aA, acl, asp}, tw, tl0, tm, +s, +lhs, C.QM{}, ty, g, +ctx, d} KOk{_, st}:
      K.err(KV, ctx, ExS{"a live scrutinee (a - scrutinee matches only in a dead region)"}, None{}, s, Some{lhs.dn(lhs)}, None{}, 0, st)
    case 1n+p FMat1{H.HAll{aq, ak, ai, aA, acl, asp}, +tw, +tl0, +tm, +s, +lhs, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      +aw = W.wnf(W.W{tl0, tl0, False{}}, aA)
      ck.go(p, FMat2{aw, aw, tl0, tw, tm, s, lhs, qt, ty, ctx, d}, KOk{VN{}, st})
    case 1n+p FMat1{tw0, tw, tl0, tm, +s, +lhs, qt, +ty, +g, +ctx, d} KOk{_, st}:
      K.err(KV, ctx, ExH{ty}, Some{ExS{"non-inferrable term"}}, s, Some{lhs.dn(lhs)}, None{}, g, st)
    case 1n+p FMat2{H.HAdt{+ak, ax, +ar, asp}, +aw, +tl0, +tw, +tm, +s, +lhs, +qt, +ty, +ctx, +d} KOk{_, st}:
      ck.go(p, FMat3{tm, s, tw, aw, lhs, qt, ty, ctx, d}, kadt.at(W.td.get(tl0, ak), ak, ar, H.h.s(aw), ctx, Some{lhs.dn(lhs)}, st))
    case 1n+p FMat2{aw0, aw, tl0, +tw, tm, +s, +lhs, qt, ty, +ctx, d} KOk{_, st}:
      K.err(KV, ctx, ExS{"a datatype"}, Some{ExH{h.all.A(tw)}}, s, Some{lhs.dn(lhs)}, None{}, 0, st)
    case 1n+p FMat3{H.HMat{+mk, +mh, +mm, ms}, +s, +tw, +aw, +lhs, +qt, +ty, +ctx, +d} KOk{VA{an, aT, +rem}, st}:
      ck.go(p, FM1{cr.find.go(rem, mk, None{}), rem, mk, mh, mm, s, tw, aw, lhs, qt, ty, ctx, d}, KOk{VN{}, st})
    case 1n+p FMat3{tm, +s, +tw, +aw, +lhs, +qt, +ty, +ctx, +d} KOk{VA{an, aT, +rem}, st}:
      match rem:
        case Nil{}:
          ka.u(UsTip{}, EsNo{}, ks.ann(C.TEfq{s}, ty, st))
        case _:
          ck.go(p, FDead1{rem, s, lhs, ty, ctx}, ck.go(p, JDead{cx.pre(ctx), ctx}, KOk{VN{}, st}))
    case 1n+p FMat3{tm, s, tw, aw, lhs, qt, ty, ctx, d} KOk{_, st}:
      K.raw(KV, "bendbis: unreachable (book_adt's view)", st)
    case 1n+p FM1{Some{+c}, +rem, +mk, mh, mm, +s, +tw, +aw, +lhs, +qt, +ty, +ctx, +d} KOk{_, st}:
      ck.go(p, FM2{c, rem, mk, mh, mm, s, tw, aw, lhs, qt, ty, ctx, d}, kr.h(kfill.go(h.adt.x(aw), KOk{cr.T(c), st}, ctx, Some{lhs.dn(lhs)}, s)))
    case 1n+p FM1{None{}, rem, +mk, +mh, +mm, +s, tw, +aw, +lhs, qt, ty, +ctx, d} KOk{_, st}:
      K.err(KV, ctx, ExS{"a constructor of " ++ S.name.key(h.adt.k(aw)) ++ " (missing, or already matched)"}, Some{ExH{H.HMat{mk, mh, mm, s}}}, s, Some{lhs.dn(lhs)}, None{}, 0, st)
    case 1n+p FM2{+c, +rem, +mk, mh, mm, +s, +tw, +aw, +lhs, +qt, +ty, +ctx, +d} KOk{tel, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FM3{c, rem, mk, mh, mm, s, tw, aw, lhs, qt, ty, ctx, d}, gl.go(U32.is_eq(cr.n(c), 0), kv.h(tel), tl, h.all.q(tw), h.all.cl(tw), cr.n(c), mk, s, ctx, lhs.dn(lhs), Ks{tl, k1, k2, k3, k4, k5, k6, k7}))
    case 1n+p FM3{+c, +rem, +mk, mh, +mm, +s, +tw, +aw, +lhs, +qt, +ty, +ctx, +d} KOk{gl, st}:
      ck.go(p, FM4{c, rem, mk, mm, s, tw, aw, lhs, qt, ty, ctx, d}, ck.go(p, JChk{lhs.ext(lhs, mk, cr.n(c)), mh, qt, kv.h(gl), 0, ctx, d}, KOk{VN{}, st}))
    # (the last constructor, and no case after it: the rest is done)
    case 1n+p FM4{+c, Con{r1, Nil{}}, +mk, H.HMat{k7, h7, m7, s7}, +s, +tw, +aw, +lhs, +qt, +ty, +ctx, +d} KOk{hc, st}:
      ck.go(p, FM6{hc, ty, mk, s}, ck.go(p, JChk{lhs, H.HMat{k7, h7, m7, s7}, qt, mat.gol(tw, aw, c, s), 0, ctx, d}, KOk{VN{}, st}))
    case 1n+p FM4{+c, Con{r1, Nil{}}, +mk, mm, +s, +tw, +aw, +lhs, +qt, +ty, +ctx, +d} KOk{+hc, st}:
      ka.mat(mk, kv.t(hc), ks.ann(C.TEfq{s}, mat.gol(tw, aw, c, s), st), s, ty, us.join(kv.us(hc), UsTip{}))
    case 1n+p FM4{+c, rem, +mk, mm, +s, +tw, +aw, +lhs, +qt, +ty, +ctx, +d} KOk{hc, st}:
      ck.go(p, FM6{hc, ty, mk, s}, ck.go(p, JChk{lhs, mm, qt, mat.gol(tw, aw, c, s), 0, ctx, d}, KOk{VN{}, st}))
    case 1n+p FM6{+hc, +ty, mk, s} KOk{+mc, st}:
      ka.u(us.join(kv.us(hc), kv.us(mc)), EsNo{}, ks.ann(C.TMat{mk, kv.t(hc), kv.t(mc), s}, ty, st))
    case 1n+p FDead1{rem, s, lhs, +ty, ctx} KOk{VB{True{}}, st}:
      ka.u(UsTip{}, EsNo{}, ks.ann(C.TEfq{s}, ty, st))
    case 1n+p FDead1{rem, +s, +lhs, ty, +ctx} KOk{_, st}:
      K.err(KV, ctx, ExS{"this match doesn't cover " ++ cr.names(rem)}, None{}, s, Some{lhs.dn(lhs)}, Some{"Note: add the missing cases, or a catch-all case."}, 0, st)

    # check-any
    case 1n+p JAny{+tm, +lhs, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      ck.go(p, FAny{tm, lhs, ty, g, ctx, d}, ck.go(p, JInf{lhs, tm, qt, ctx, d, Nil{}}, KOk{VN{}, st}))
    case 1n+p FAny{+tm, +lhs, +ty, +g, +ctx, +d} KOk{+xi, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.any.at(W.compare(False{}, W.W{tl, tl, False{}}, kv.ty(xi), ty, d), xi, tm, lhs, ty, g, ctx, tl, Ks{tl, k1, k2, k3, k4, k5, k6, k7})

    # check-let, binding by binding (each value in the outer context)
    case 1n+p JLet{Nil{}, +j, +us, +fctx, +all, +cl, +s, +lhs, +qt, +ty, +g, +ctx, +d, vx} KOk{_, st}:
      ck.go(p, FLetN{us, all, s, lhs, ty, ctx, d, vx}, ck.go(p, JChk{lhs, W.apL(cl, let.xs(all, d)), qt, ty, g, fctx, (d + hbs.len(all) : U32)}, KOk{VN{}, st}))
    case 1n+p JLet{Con{H.HB{+k, i, +q, v}, t}, +j, +us, +fctx, +all, +cl, +s, +lhs, +qt, +ty, +g, +ctx, +d, vx} KOk{_, st}:
      ck.go(p, FLetC{lhs.kind(lhs, q), t, j, us, fctx, all, cl, s, lhs, qt, ty, g, ctx, d, k, q, vx}, ck.go(p, JInf{lhs, v, C.q.dem(q, qt), ctx, d, Nil{}}, KOk{VN{}, st}))
    case 1n+p FLetN{us, +all, +s, +lhs, +ty, +ctx, +d, vx} KOk{+fc, st}:
      uses.closes.go(all, KOk{VS{kv.us(fc)}, st}, ctx, d, s, lhs.dn(lhs), us, ty, C.TLet{let.bnds(all, d, List.reverse(&2, C.Tm, vx)), kv.t(fc), s})
    case 1n+p FLetC{C.QM{}, t, +j, +us, +fctx, +all, +cl, +s, +lhs, +qt, +ty, +g, +ctx, +d, +k, +q, vx} KOk{+vi, Ks{tl, k1, k2, +k3, k4, k5, k6, k7}}:
      ck.go(p, FLetJ{vi, t, j, us, fctx, all, cl, s, lhs, qt, ty, g, ctx, d, k, q, vx}, ck.go(p, FQuiet{k3}, ck.go(p, JKind{lhs, kv.ty(vi), q, k, ctx, d, s}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})))
    case 1n+p FLetC{_, t, +j, +us, +fctx, +all, +cl, +s, +lhs, +qt, +ty, +g, +ctx, +d, +k, +q, vx} KOk{+vi, st}:
      ck.go(p, JLet{t, (j + 1 : U32), us.add(us, kv.us(vi)), cx.set(fctx, (d + j : U32), An{q, k, kv.ty(vi)}), all, cl, s, lhs, qt, ty, g, ctx, d, kv.t(vi) <> vx}, KOk{VN{}, st})
    case 1n+p FLetJ{+vi, t, +j, +us, +fctx, +all, +cl, +s, +lhs, +qt, +ty, +g, +ctx, +d, +k, +q, vx} KOk{_, st}:
      ck.go(p, JLet{t, (j + 1 : U32), us.add(us, kv.us(vi)), cx.set(fctx, (d + j : U32), An{q, k, kv.ty(vi)}), all, cl, s, lhs, qt, ty, g, ctx, d, kv.t(vi) <> vx}, KOk{VN{}, st})

    # tele_check
    case 1n+p JTele{lhs, tel, Nil{}, qt, ctx, d, s, us, ys} KOk{_, st}:
      KOk{VT{us, tel, List.reverse(&2, C.Tm, ys)}, st}
    case 1n+p JTele{+lhs, tel, Con{+x, rest}, +qt, +ctx, +d, +s, us, ys} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FTele1{W.wnf(W.W{tl, tl, False{}}, tel), x, rest, lhs, qt, ctx, d, s, us, ys}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    case 1n+p FTele1{H.HAll{+aq, ak, ai, +aA, +acl, asp}, +x, rest, +lhs, +qt, +ctx, +d, +s, us, ys} KOk{_, st}:
      ck.go(p, FTele2{acl, x, rest, lhs, qt, ctx, d, s, us, ys}, ck.go(p, JChk{lhs, x, C.q.dem(aq, qt), aA, 0, ctx, d}, KOk{VN{}, st}))
    case 1n+p FTele1{_, x, rest, +lhs, qt, +ctx, d, +s, us, ys} KOk{_, st}:
      K.err(KV, ctx, ExS{"unreachable (a telescope binds its parameters and fields)"}, None{}, s, Some{lhs.dn(lhs)}, None{}, 0, st)
    # (the next argument's head read here, not by a JTele)
    case 1n+p FTele2{acl, x, Nil{}, lhs, qt, ctx, d, s, us, ys} KOk{+xc, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      KOk{VT{us.add(us, kv.us(xc)), W.apc(tl, acl, x), List.reverse(&2, C.Tm, kv.t(xc) <> ys)}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}}
    case 1n+p FTele2{acl, x, Con{+x2, rest2}, +lhs, +qt, +ctx, +d, +s, us, ys} KOk{+xc, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FTele1{W.wnf(W.W{tl, tl, False{}}, W.apc(tl, acl, x)), x2, rest2, lhs, qt, ctx, d, s, us.add(us, kv.us(xc)), kv.t(xc) <> ys}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})

    # term_check_kind
    case 1n+p JKind{+lhs, T, +q, +k, +ctx, +d, +s} KOk{_, Ks{tl, ct, tp, rs, +g, fs, hols, el}}:
      +gid : U32 = (g + 1 : U32)
      +st1 : Ks = Ks{tl, ct, tp, rs, gid, fs, hols, el}
      ck.go(p, FKindC{gid, q, k, s, st1}, ck.go(p, JChk{lhs, T, C.QN{}, H.HTyp{H.HQua{lhs.kind(lhs, q), C.NoSp{}}, s}, gid, ctx, d}, KOk{VN{}, st1}))

    # ctx_dead: a live binder at an emptied datatype
    case 1n+p JDead{Nil{}, ctx} KOk{_, st}:
      KOk{VB{False{}}, st}
    case 1n+p JDead{Con{An{C.QN{}, k, A}, rest}, ctx} KOk{_, st}:
      ck.go(p, JDead{rest, ctx}, KOk{VN{}, st})
    case 1n+p JDead{Con{An{q, k, A}, rest}, ctx} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FDead2{W.wnf(W.W{tl, tl, False{}}, A), tl, rest, ctx}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    case 1n+p FDead2{H.HAdt{+ak, ax, +ar, +asp}, +tl0, +rest, +ctx} KOk{_, st}:
      ck.go(p, FDead3{rest, ctx}, kadt.at(W.td.get(tl0, ak), ak, ar, asp, ctx, None{}, st))
    case 1n+p FDead2{_, tl0, +rest, +ctx} KOk{_, st}:
      ck.go(p, JDead{rest, ctx}, KOk{VN{}, st})
    case 1n+p FDead3{rest, ctx} KOk{VA{an, aT, Nil{}}, st}:
      KOk{VB{True{}}, st}
    case 1n+p FDead3{+rest, +ctx} KOk{_, st}:
      ck.go(p, JDead{rest, ctx}, KOk{VN{}, st})

    # def_inst
    case 1n+p JInst{+lhs, +k, +s, +b, +td, +sp, +ctx, +d} KOk{_, st}:
      KOk{VCold{JInst{lhs, k, s, b, td, sp, ctx, d}, Nil{}}, st}
    # def_check (a template's ~ binders as opaque constants: see JDefT)
    case 1n+p JDef{+k, +td, +z} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FDef1{U32.is_eq(td.x(td), 0), tele.qs(W.W{tl, tl, False{}}, td.T(td)), k, td, z}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}})
    case 1n+p FDef1{True{}, qs, +k, +td, +z} KOk{_, st}:
      ck.go(p, JChk{Lhs{H.HRef{k, C.NoSp{}, False{}}, W.td.n(td), k, qs, td.u(td), z}, td.v(td), C.QL{}, td.T(td), 0, CxTip{}, 0}, KOk{VN{}, st})
    case 1n+p FDef1{False{}, qs, +k, +td, +z} KOk{_, Ks{+tl, k1, k2, k3, k4, k5, k6, k7}}:
      ck.go(p, FSetTl{tl}, ck.go(p, JDefT{td.x(td), H.HRef{k, C.NoSp{}, False{}}, td.v(td), td.T(td), k, (W.td.n(td) - td.x(td) : U32), qs, td.u(td), z}, KOk{VN{}, Ks{tl, k1, k2, k3, k4, k5, k6, k7}}))
    case 1n+p FSetTl{tl0} KOk{r, Ks{tl, k1, k2, k3, k4, k5, k6, k7}}:
      KOk{r, Ks{tl0, k1, k2, k3, k4, k5, k6, k7}}

    # def_check's ~ binders: gen.tlds[k~x], a bodiless Base-like def
    case 1n+p JDefT{+j, +t, +v, +T, +k, +n, +qs, +u, +z} KOk{_, st}:
      KOk{VCold{JDefT{j, t, v, T, k, n, qs, u, z}, Nil{}}, st}
# ck.go to the end. ck.go applies no closure, so it and all it calls stay
# fork-free (DESIGN.md, R3): its cold rules (check-rfl, check-hol,
# check-rwt, check-ctr's error path, def_inst, JDefT's ~ binders, infer-ref
# of an unknown name: do-blocks in the checker's monad) it hands back unrun
# (VCold, with the jobs and frames that wait on their answers); here they
# run, their own jobs through ck.run again, then the jobs that wait,
# through ck.go.
def ck.run(+fuel: Nat, j: KJ, kr: KR<KV>) -> KR<KV>:
  match fuel j kr:
    case 0n _ KErr{e}:
      KErr{e}
    case 0n _ KOk{_, st}:
      K.raw(KV, "bendbis: the checker ran out of fuel", st)

    # ck.go's answer: a cold job it handed back runs, then the jobs that
    # wait on it (innermost first); an answer, or an error, passes them in
    # order (an error stops at term_check_kind's catch, as in ck.go)
    case 1n+p JDrive{Nil{}} KOk{VCold{cj, ks}, st}:
      ck.run(p, JDrive{ks}, ck.run(p, cj, KOk{VN{}, st}))
    case 1n+p JDrive{Nil{}} r:
      r
    case 1n+p JDrive{Con{f, t}} KOk{VCold{cj, ks}, st}:
      ck.run(p, JDrive{kj.cat(ks, f <> t)}, ck.run(p, cj, KOk{VN{}, st}))
    case 1n+p JDrive{Con{f, t}} r:
      ck.run(p, JDrive{t}, ck.go(p, f, r))

    case 1n+p JIRef{W.TdNo{}, +k, +s, +b, qt, +ctx, d, sp, +lhs} KOk{_, st}:
      (do K<KV>:
        +fl : S.Fl <- K.fl(s)
        K.err(KV, ctx, ExS{"a defined name"}, Some{ExH{H.HRef{k, s, b}}}, s, Some{lhs.dn(lhs)}, do.note(fl, k), 0))(st)
    case 1n+p JChk{+lhs, H.HRfl{+s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      (do K<KV>:
        +w : W.W <- K.w()
        +r : Rf = rfl.go(w, W.wnf.c(w, W.cm.new(), ty), d)
        +tw : H.H = rf.tw(r)
        K.if(KV, h.is_eql(tw),
          sa => K.if(KV, rf.ok(r),
            sb => (do K<KV>:
              t : C.Tm <- K.ann(C.TRfl{s}, ty)
              return VU{UsTip{}, EsNo{}, t})(sb),
            K.err(KV, ctx, ExH{h.eql.a(tw)}, Some{ExH{h.eql.b(tw)}}, s, Some{lhs.dn(lhs)}, Some{"Note: the left side of the equality is the expected, the right side is the observed."}, 0), sa),
          K.err(KV, ctx, ExH{ty}, Some{ExS{"non-inferrable term"}}, s, Some{lhs.dn(lhs)}, None{}, g)))(st)
    case 1n+p JChk{+lhs, H.HHol{+k, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      K.if(KV, String.eq(k, "TODO"),
        sa => (do K<KV>:
          t : C.Tm <- K.ann(C.THol{k, s}, ty)
          return VU{UsTip{}, EsNo{}, t})(sa),
        K.err(KV, ctx, ExH{ty}, Some{ExH{H.HHol{k, s}}}, s, Some{lhs.dn(lhs)}, None{}, g), st)
    case 1n+p JChk{+lhs, H.HRwt{+e, +pm, +f, +s}, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      (do K<KV>:
        +ei : KV <- (sx => ck.run(p, JInf{lhs, e, qt, ctx, d, Nil{}}, KOk{VN{}, sx}))
        +w : W.W <- K.w()
        +ew : H.H = W.wnf(w, kv.ty(ei))
        K.if(KV, h.is_eql(ew),
          sa => (do K<KV>:
            K.nop()
            +ea : H.H = h.eql.a(ew)
            +eT : H.H = h.eql.T(ew)
            pc : KV <- (sx => ck.run(p, JChk{lhs, pm, C.QN{}, H.HAll{C.QL{}, "_", 0, eT, H.ClRwt{ea, eT, s}, s}, 0, ctx, d}, KOk{VN{}, sx}))
            +w2 : W.W <- K.w()
            +bgol : H.H = W.ap(W.ap(pm, h.eql.b(ew), C.NoSp{}), e, C.NoSp{})
            K.if(KV, W.compare(False{}, w2, bgol, ty, d),
              sb => (do K<KV>:
                +fc : KV <- (sx => ck.run(p, JChk{lhs, f, qt, W.ap(W.ap(pm, ea, C.NoSp{}), H.HRfl{s}, C.NoSp{}), 0, ctx, d}, KOk{VN{}, sx}))
                t : C.Tm <- K.ann(C.TRwt{kv.t(ei), kv.t(pc), kv.t(fc), s}, ty)
                return VU{us.add(kv.us(ei), kv.us(fc)), EsNo{}, t})(sb),
              K.err(KV, ctx, ExH{ty}, Some{ExH{bgol}}, s, Some{lhs.dn(lhs)}, None{}, g)))(sa),
          K.err(KV, ctx, ExS{"an equation {a == b : T}"}, Some{ExH{kv.ty(ei)}}, C.sp.or(H.h.s(e), s), Some{lhs.dn(lhs)}, None{}, 0)))(st)
    case 1n+p FCtr1{CfNo{}, +k, +xs, +s, +lhs, +qt, +ty, +g, +ctx, +d} KOk{_, st}:
      (do K<KV>:
        +w : W.W <- K.w()
        +tw : H.H = W.wnf(w, ty)
        +bk : Map<&2, W.Td> <- K.tl()
        +ct : Map<&2, W.Cr> <- K.ct()
        K.if(KV, h.is_adt(tw),
          sa => (do K<KV>:
            +a : KV <- kadt(W.td.get(bk, h.adt.k(tw)), h.adt.k(tw), h.adt.r(tw), H.h.s(tw), ctx, Some{lhs.dn(lhs)})
            +cs : List<&2, W.Cr> = kv.c(a)
            +c : W.Cr = cr.get(cs, k)
            K.if(KV, cr.has(cs, k),
              K.if(KV, U32.is_eq(hs.len(xs), cr.n(c)),
                sb => (do K<KV>:
                  +tel : H.H <- kfill(h.adt.x(tw), cr.T(c), ctx, Some{lhs.dn(lhs)}, s)
                  +tc : KV <- (sx => ck.run(p, JTele{lhs, tel, xs, qt, ctx, d, s, UsTip{}, Nil{}}, KOk{VN{}, sx}))
                  t : C.Tm <- K.ann(C.TCtr{k, kv.xs(tc), s}, ty)
                  return VU{kv.us(tc), EsNo{}, t})(sb),
                sb => K.err(KV, ctx, ExS{S.name.key(k) ++ " with " ++ U32.show(cr.n(c)) ++ Bool.pick(String, U32.is_eq(cr.n(c), 1), " field", " fields")}, Some{ExH{H.HCtr{k, xs, s}}}, s, Some{lhs.dn(lhs)}, None{}, 0)(sb)),
              K.if(KV, ct.has(ct, k),
                sb => K.err(KV, ctx, ExH{ty}, Some{ExH{H.HRef{cr.f(ct.get(ct, k)), s, False{}}}}, s, Some{lhs.dn(lhs)}, None{}, g)(sb),
                sb => K.err(KV, ctx, ExS{"a declared constructor (" ++ S.name.key(h.adt.k(tw)) ++ " declares " ++ cr.names(cs) ++ ")"}, Some{ExH{H.HCtr{k, xs, s}}}, s, Some{lhs.dn(lhs)}, None{}, 0)(sb))))(sa),
          sa => (do K<KV>:
            K.nop()
            +fam : Maybe<&2, String> = fam.of(ct, k)
            K.err(KV, ctx, ExH{ty}, Some{fam.obs(fam, s)}, s, Some{lhs.dn(lhs)}, dt.note(fam, dt.find(bk, k)), g))(sa)))(st)
    case 1n+p JInst{+lhs, +k, +s, +b, +td, +sp, +ctx, +d} KOk{_, st}:
      +x = td.x(td)
      +xs = hs.take(sp, x)
      K.if(KV, U32.is_lt(hs.len(xs), x),
        K.err(KV, ctx, ExS{"a template applied to closed ~ arguments (a def parameter is not comptime)"}, Some{ExH{H.HRef{k, s, b}}}, s, Some{lhs.dn(lhs)}, None{}, 0),
        sa => (do K<KV>:
          +tv : KV <- K.catch(K.quiet(sx => ck.run(p, JTele{lhs, td.T(td), xs, C.QN{}, CxTip{}, d, s, UsTip{}, Nil{}}, KOk{VN{}, sx})), e => inst.var(e, k, s, b, ctx, d, lhs.dn(lhs)))
          +key : String = tkey(xs)
          K.if(KV, Nat.is_gt(String.length(key), 32768n),
            K.err(KV, ctx, ExS{"a ~ argument that stops growing"}, Some{ExH{H.HRef{k, s, b}}}, s, Some{lhs.dn(lhs)}, None{}, 0),
            sb => (do K<KV>:
              +tp : Map<&2, String> <- K.tp(k)
              +o : String = C.mp.get(String, "", tp, key)
              K.if(KV, String.is_empty(o),
                sc => (do K<KV>:
                  K.nop()
                  +z : U32 = (lhs.z(lhs) + 1 : U32)
                  K.if(KV, U32.is_gt(z, 64),
                    K.err(KV, ctx, ExS{"a template that stops instantiating itself (64 levels at most)"}, Some{ExH{H.HRef{k, s, b}}}, s, Some{lhs.dn(lhs)}, None{}, 0),
                    sd => (do K<KV>:
                      K.nop()
                      +md : Map<&2, String> <- K.tp("~")
                      +o2 : String = inst.name(String.is_empty(C.mp.get(String, "", md, "~")), k, key, tp)
                      K.set_tp(k, Map.set(&2, String, tp, key, o2))
                      +n : U32 = (W.td.n(td) - x : U32)
                      +T : H.H = kv.ret(tv)
                      +v : H.H = hs.apply(td.v(td), xs)
                      K.set_td(o2, W.TdDef{n, 0, T, None{}, False{}, td.u(td), False{}, False{}, None{}})
                      rs0 : Map<&2, Bool> <- K.rs_swap(Map.new(&2, Bool))
                      cs0 : List<&2, W.Car> <- K.el_swap(Nil{})
                      r : KV <- (sx => ck.run(p, JDef{o2, W.TdDef{n, 0, T, Some{v}, False{}, td.u(td), False{}, False{}, None{}}, z}, KOk{VN{}, sx}))
                      rsi : Map<&2, Bool> <- K.rs_swap(rs0)
                      csi : List<&2, W.Car> <- K.el_swap(cs0)
                      K.set_td(o2, W.TdDef{n, 0, T, Some{v}, False{}, td.u(td), False{}, False{}, Some{W.Dn{rsi, kv.t(r), csi}}})
                      return VK{o2})(sd)))(sc),
                sc => (do K<KV>:
                  +bk : Map<&2, W.Td> <- K.tl()
                  K.if(KV, Bool.and(Bool.not(td.has_v(W.td.get(bk, o))), Bool.not(String.eq(o, lhs.dn(lhs)))),
                    K.err(KV, ctx, ExS{"a decreasing self-call (arguments are read left to right: each passed unchanged until one shrinks)"}, Some{ExH{H.HRef{k, s, b}}}, s, Some{lhs.dn(lhs)}, None{}, 0),
                    K.pure(KV, VK{o})))(sc)))(sb)))(sa), st)

    case 1n+p JDefT{+j, +t, +v, +T, +k, +n, +qs, +u, +z} KOk{_, st}:
      K.if(KV, U32.is_eq(j, 0),
        sa => ck.run(p, JChk{Lhs{t, n, k, qs, u, z}, v, C.QL{}, T, 0, CxTip{}, 0}, KOk{VN{}, sa}),
        sa => (do K<KV>:
          +w : W.W <- K.w()
          +tw : H.H = W.wnf(w, T)
          +bk : Map<&2, W.Td> <- K.tl()
          +o : String = k ++ "~" ++ h.all.k(tw)
          K.if(KV, h.is_all(tw),
            K.if(KV, td.has(bk, o),
              K.err(KV, CxTip{}, ExS{"a fresh ~ binder name"}, Some{ExS{h.all.k(tw)}}, H.h.s(tw), None{}, None{}, 0),
              sb => (do K<KV>:
                K.set_td(o, W.TdDef{0, 0, h.all.A(tw), None{}, True{}, False{}, False{}, False{}, None{}})
                +r : H.H = H.HRef{o, C.NoSp{}, False{}}
                (sx => ck.run(p, JDefT{(j - 1 : U32), H.HApp{t, r, C.NoSp{}}, W.ap(v, r, C.NoSp{}), W.apc(W.w.real(w), h.all.cl(tw), r), k, n, qs, u, z}, KOk{VN{}, sx})))(sb)),
            K.err(KV, CxTip{}, ExS{"unreachable (a telescope binds its parameters and fields)"}, None{}, C.NoSp{}, Some{k}, None{}, 0)))(sa), st)

    # any other job: ck.go, then its answer finished
    case 1n+p hj r:
      ck.run(p, JDrive{Nil{}}, ck.go(p, hj, r))

# the checker on a job
def ck(j: KJ) -> K(KV):
  st => ck.run(4294967295n, j, KOk{VN{}, st})

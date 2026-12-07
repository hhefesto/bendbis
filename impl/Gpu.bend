import Base
import ../Spec.bend as S
import ./Elab.bend as E
import ./Compile.bend as K
import ./Map.bend as M

# The GPU lane: which defs a `f!(x)` may run on the GPU, their code for
# the device, and the code that hands them over.
#
# A def is fit for the device when its live parameters and its answer
# are numbers (U32, Nat, or a datatype whose constructors have no live
# field) and its body is made of: variables, such numbers, lets, matches
# on a Nat or on such a datatype, calls of fit defs on all their
# arguments, and parallel lets of those. So no node is made, no closure,
# nothing is counted or freed: on the device a value is one word. A
# `f!(x)` whose f, or a def f may call, is not fit runs on the CPU.
#
# A fit def gets its body twice more, as statements (no expression
# block, a call of itself that ends it is a loop):
#
# - d<k>, for the device (OUT.gpu.cu): a parallel let's calls run one
#   after the other, on the lane's own stack;
# - x<k>, the expansion, on the host, for a def that forks: a parallel
#   let's calls are expanded in turn while fewer than g_lanes are side by
#   side, and are tasks from there on; so is any call met of a def that
#   loops and does not fork. A task not yet run answers BB_PEND, which
#   goes up at once; the runtime runs the tasks of a round on the GPU and
#   expands again with their answers (rt/runtime.c: rt_bang).

# Types whose values are one word
# -------------------------------

# What a def may call
# -------------------

# the defs t names where it runs
def lrefs(t: S.Tm, acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case S.Ref{k}:
      Con{k, acc}
    case S.Ann{x, u}:
      lrefs(x, acc)
    case S.Let{S.Q0{}, a, b}:
      lrefs(b, acc)
    case S.Let{q, a, b}:
      lrefs(a, lrefs(b, acc))
    case S.Lam{q, b}:
      lrefs(b, acc)
    case S.Ap{S.Q0{}, a, x}:
      lrefs(a, acc)
    case S.Ap{q, a, x}:
      lrefs(a, lrefs(x, acc))
    case S.Tup{S.Q0{}, a, b}:
      lrefs(b, acc)
    case S.Tup{q, a, b}:
      lrefs(a, lrefs(b, acc))
    case S.Prj{h}:
      lrefs(h, acc)
    case S.Mat{k, h, m}:
      lrefs(h, lrefs(m, acc))
    case S.Rwt{e, p, b}:
      lrefs(e, lrefs(b, acc))
    case o:
      acc

def nm(dn: List<&2, String>, k: Nat) -> String:
  Maybe.default(&2, String, List.get(&2, String, dn, k), "")

# Base's arithmetic, which the compiler writes in C: its body is not read
def is.intr(dn: List<&2, String>, k: Nat) -> Bool:
  Bool.not(String.is_empty(K.intr(nm(dn, k))))

# Base's arithmetic in the number lane, on numbers of their C types (a
# U32 a uint32_t, a Nat a uint64_t of 63 bits, a Cmp 0 1 2): what
# K.intr says on words, here on the numbers themselves.
def nintr(+n: String) -> String:
  K.intr.go([K.KVS{"Nat.add", "((v0 + v1) & N_M63)"}, K.KVS{"Nat.sub", "(v0 > v1 ? v0 - v1 : (uint64_t)0)"}, K.KVS{"Nat.mul", "((v0 * v1) & N_M63)"},
    K.KVS{"Nat.div", "(v1 == 0 ? (uint64_t)0 : v0 / v1)"}, K.KVS{"Nat.divmod", "mkp(v1 == 0 ? (uint64_t)0 : v0 / v1, v1 == 0 ? v0 : v0 % v1)"}, K.KVS{"Nat.mod", "(v1 == 0 ? v0 : v0 % v1)"}, K.KVS{"Nat.cmp", "(uint32_t)(v0 < v1 ? 0 : v0 == v1 ? 1 : 2)"},
    K.KVS{"Nat.double", "((v0 << 1) & N_M63)"}, K.KVS{"Nat.min", "(v0 < v1 ? v0 : v1)"}, K.KVS{"Nat.max", "(v0 < v1 ? v1 : v0)"},
    K.KVS{"U32.add", "(uint32_t)(v0 + v1)"}, K.KVS{"U32.sub", "(uint32_t)(v0 - v1)"},
    K.KVS{"U32.mul", "(uint32_t)(v0 * v1)"}, K.KVS{"U32.div", "(v1 == 0 ? (uint32_t)0 : (uint32_t)(v0 / v1))"}, K.KVS{"U32.mod", "(v1 == 0 ? v0 : (uint32_t)(v0 % v1))"},
    K.KVS{"U32.and", "(uint32_t)(v0 & v1)"}, K.KVS{"U32.or", "(uint32_t)(v0 | v1)"}, K.KVS{"U32.xor", "(uint32_t)(v0 ^ v1)"},
    K.KVS{"U32.not", "(uint32_t)~v0"}, K.KVS{"U32.shl", "(uint32_t)(v0 << 1)"}, K.KVS{"U32.shr", "(uint32_t)(v0 >> 1)"},
    K.KVS{"U32.shln", "(v1 >= 32 ? (uint32_t)0 : (uint32_t)(v0 << v1))"}, K.KVS{"U32.shrn", "(v1 >= 32 ? (uint32_t)0 : (uint32_t)(v0 >> v1))"}, K.KVS{"U32.cmp", "(uint32_t)(v0 < v1 ? 0 : v0 == v1 ? 1 : 2)"},
    K.KVS{"U32.inc", "(uint32_t)(v0 + 1)"}, K.KVS{"U32.to_nat", "(uint64_t)v0"}, K.KVS{"U32.from_nat", "(uint32_t)v0"}, K.KVS{"U32.min", "(v0 < v1 ? v0 : v1)"}, K.KVS{"U32.max", "(v0 < v1 ? v1 : v0)"},
    K.KVS{"U32.to_f32", "(float)v0"}, K.KVS{"F32.to_u32", "f_to_u32(v0)"}, K.KVS{"F32.from_nat", "(float)v0"}, K.KVS{"F32.bits", "FBITS(v0)"},
    K.KVS{"F32.add", "(v0 + v1)"}, K.KVS{"F32.sub", "(v0 - v1)"}, K.KVS{"F32.mul", "(v0 * v1)"}, K.KVS{"F32.div", "(v0 / v1)"},
    K.KVS{"F32.mod", "(float)fmod(v0, v1)"}, K.KVS{"F32.pow", "(float)pow(v0, v1)"}, K.KVS{"F32.atan2", "(float)atan2(v0, v1)"},
    K.KVS{"F32.neg", "(-v0)"}, K.KVS{"F32.abs", "(float)fabs(v0)"}, K.KVS{"F32.sqrt", "(float)sqrt(v0)"}, K.KVS{"F32.exp", "(float)exp(v0)"},
    K.KVS{"F32.log", "(float)log(v0)"}, K.KVS{"F32.log2", "(float)log2(v0)"}, K.KVS{"F32.log10", "(float)log10(v0)"}, K.KVS{"F32.sin", "(float)sin(v0)"},
    K.KVS{"F32.cos", "(float)cos(v0)"}, K.KVS{"F32.tan", "(float)tan(v0)"}, K.KVS{"F32.asin", "(float)asin(v0)"}, K.KVS{"F32.acos", "(float)acos(v0)"},
    K.KVS{"F32.atan", "(float)atan(v0)"}, K.KVS{"F32.sinh", "(float)sinh(v0)"}, K.KVS{"F32.cosh", "(float)cosh(v0)"}, K.KVS{"F32.tanh", "(float)tanh(v0)"},
    K.KVS{"F32.floor", "(float)floor(v0)"}, K.KVS{"F32.ceil", "(float)ceil(v0)"}, K.KVS{"F32.trunc", "(float)trunc(v0)"},
    K.KVS{"F32.is_eq", "(uint32_t)(v0 == v1)"}, K.KVS{"F32.is_ne", "(uint32_t)(v0 != v1)"}, K.KVS{"F32.is_lt", "(uint32_t)(v0 < v1)"},
    K.KVS{"F32.is_le", "(uint32_t)(v0 <= v1)"}, K.KVS{"F32.is_gt", "(uint32_t)(v0 > v1)"}, K.KVS{"F32.is_ge", "(uint32_t)(v0 >= v1)"},
    K.KVS{"F32.min", "(v0 < v1 ? v0 : v1)"}, K.KVS{"F32.max", "(v0 < v1 ? v1 : v0)"}, K.KVS{"F32.square", "(v0 * v0)"}], n)

# Base's defs of any type, in the CPU's number lane: each a C macro n<k>
# over its live parameters (C picks the function by the arguments'
# types: rt/runtime.c, A_HELPERS). The array operations, on a handle;
# Array.fork's two handles are one block counted twice, Array.join lets
# one go; Bool.pick is C's choice.
def mintr(+n: String) -> String:
  K.intr.go([K.KVS{"Array.get", "aget(v1, v2)"}, K.KVS{"Array.get_unchecked", "aget(v1, v2)"}, K.KVS{"Array.set", "aset(v1, v2, v3)"},
    K.KVS{"Array.swap", "aswap(v1, v2, v3)"}, K.KVS{"Array.size", "asize(v1)"}, K.KVS{"Array.clone", "aclone(v1)"},
    K.KVS{"Array.fork", "afork(v1)"}, K.KVS{"Array.join", "ajoin(v1, v2)"}, K.KVS{"Array.new", "anew(v1, v2)"},
    K.KVS{"Bool.pick", "((v1) ? (v2) : (v3))"}], n)

def is.mac(dn: List<&2, String>, k: Nat) -> Bool:
  Bool.not(String.is_empty(mintr(nm(dn, k))))

# Those the device has (d<k>): its cells are the device's copy; no array
# is made there (Array.new and Array.clone are the CPU's).
def dmintr(+n: String) -> String:
  K.intr.go([K.KVS{"Array.get", "aget(v1, v2)"}, K.KVS{"Array.get_unchecked", "aget(v1, v2)"}, K.KVS{"Array.set", "aset(v1, v2, v3)"},
    K.KVS{"Array.swap", "aswap(v1, v2, v3)"}, K.KVS{"Array.size", "asize(v1)"},
    K.KVS{"Array.fork", "afork(v1)"}, K.KVS{"Array.join", "ajoin(v1, v2)"},
    K.KVS{"Bool.pick", "((v1) ? (v2) : (v3))"}], n)

# Those the expansion has (x<k>): it has no cell, an array is a token
# there (rt/runtime.c), so Array.fork and Array.join only.
def xmintr(+n: String) -> String:
  K.intr.go([K.KVS{"Array.fork", "xfork(v1)"}, K.KVS{"Array.join", "xjoin(v1, v2)"}, K.KVS{"Bool.pick", "((v1) ? (v2) : (v3))"}], n)

# a macro's text in a mode (0 the device, 1 the expansion, 2 the CPU's number lane), "" where the mode has none
def mac.text(mode: Nat, +n: String) -> String:
  match mode:
    case 0n:
      dmintr(n)
    case 1n:
      xmintr(n)
    case m:
      mintr(n)

def is.xmac(dn: List<&2, String>, k: Nat) -> Bool:
  Bool.not(String.is_empty(xmintr(nm(dn, k))))

# a def the general code has C for and the number lane has none: it is
# the general code's (its Base body, bit by bit, is not what runs)
def gen.only(+dn: List<&2, String>, +k: Nat) -> Bool:
  Bool.and(Bool.not(String.is_empty(K.intr(nm(dn, k)))), String.is_empty(nintr(nm(dn, k))))

def dnext(skip: Bool, k: Nat, r: List<&2, Nat>, bk: S.Book) -> List<&2, Nat>:
  match skip:
    case True{}:
      r
    case False{}:
      lrefs(K.body.at(bk, k), r)

# the defs a run of the defs in todo may call
def dreach(+f: Nat, todo: List<&2, Nat>, +seen: List<&2, Nat>, +bk: S.Book, +dn: List<&2, String>) -> List<&2, Nat>:
  match f todo:
    case 0n o:
      seen
    case 1n+g Nil{}:
      seen
    case 1n+g Con{+k, r}:
      dreach(g, dnext(Bool.or(K.has(seen, k), is.intr(dn, k)), k, r, bk), K.reach.seen(K.has(seen, k), k, seen), bk, dn)

# 1 + the def a call calls, or 0
def callee(t: S.Tm) -> Nat:
  match t:
    case S.Ref{k}:
      1n+k
    case S.Ap{q, a, x}:
      callee(a)
    case S.Ann{x, T}:
      callee(x)
    case S.Let{S.Q0{}, a, b}:
      callee(b)
    case o:
      0n

def put(c: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match c:
    case 0n:
      acc
    case 1n+k:
      Con{k, acc}

# the defs t calls with a `!`
def bangs(t: S.Tm, acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case S.Let{S.Q0{}, S.Lab{3n}, b}:
      put(callee(b), bangs(b, acc))
    case S.Ann{x, u}:
      bangs(x, acc)
    case S.Let{q, a, b}:
      bangs(a, bangs(b, acc))
    case S.Lam{q, b}:
      bangs(b, acc)
    case S.Ap{q, a, x}:
      bangs(a, bangs(x, acc))
    case S.Tup{q, a, b}:
      bangs(a, bangs(b, acc))
    case S.Prj{h}:
      bangs(h, acc)
    case S.Mat{k, h, m}:
      bangs(h, bangs(m, acc))
    case S.Rwt{e, p, b}:
      bangs(e, bangs(b, acc))
    case o:
      acc

def bangs.if(live: Bool, v: S.Tm, acc: List<&2, Nat>) -> List<&2, Nat>:
  match live:
    case True{}:
      bangs(v, acc)
    case False{}:
      acc

def bangs.all(bk: S.Book, +k: Nat, +seen: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match bk:
    case Nil{}:
      acc
    case Con{S.Def{T, v}, r}:
      bangs.all(r, 1n+k, seen, bangs.if(K.has(seen, k), v, acc))

# Contexts
# --------

# The book and its tables.
type GB is Data:
  GB{+labs: List<&2, K.LI>, +ars: List<&2, Nat>, +bl: E.BL, +bk: S.Book, +dn: List<&2, String>, +u32k: Nat, +natk: Nat, +recs: List<&2, Nat>, +ltys: List<&2, Nat>, +f32k: Nat, +arrk: Nat, +sigk: Nat, +lane: Nat}

def gb.bk(b: GB) -> S.Book:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      bk

def gb.dn(b: GB) -> List<&2, String>:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      dn

# the def's place of the datatype whose first constructor is Base's i-th
# label (0n: U32's, 8n: Nat's zero)
def tyk(ts: List<&2, E.TI>, +bl: E.BL, +i: Nat) -> Nat:
  match ts:
    case Nil{}:
      999999n
    case Con{E.TI{k, cs}, r}:
      Bool.pick(Nat, Nat.is_eq(K.hd.lab(cs), E.bl.get(bl, i)), k, tyk(r, bl, i))

# the place of the def named n (900000n where there is none)
def glo.k(g: E.Glo, n: String) -> Nat:
  match g:
    case E.Glo{names, types, laws, bl}:
      E.k.of(M.get(E.GE, names, n))

def gb.u32k(b: GB) -> Nat:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      u32k

def gb.f32k(b: GB) -> Nat:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      f32k

def gb.arrk(b: GB) -> Nat:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      arrk

def gb.sigk(b: GB) -> Nat:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      sigk

# which lane the book is read for: 0 the device, 2 the CPU's number lane
def gb.lane(b: GB) -> Nat:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      lane

# def k is a macro of the book's lane
def mac.ok(+b: GB, k: Nat) -> Bool:
  Bool.not(String.is_empty(mac.text(gb.lane(b), nm(gb.dn(b), k))))

# Keys
# ----
# A type of the number lane, as a number h: 0 for none; 1 + its
# datatype's place; 1 + 990001 for an Array<F32> and 1 + 990002 for an
# Array<U32> (a handle to the block: AF, AU); and, for a pair A & B of
# two such types that are no pairs themselves, 1 + 2000000 + 1000000*ka
# + kb (a struct of the two, P<ka>_<kb>). F32, arrays and pairs are the
# CPU's number lane's only: the device's GB has no place for them.

def pair.h(+a: Nat, +b: Nat) -> Nat:
  Bool.pick(Nat, Bool.and(Bool.and(Nat.is_gt(a, 0n), Nat.is_gt(b, 0n)), Bool.and(Nat.is_lt(a, 1000001n), Nat.is_lt(b, 1000001n))),
    Nat.add(2000001n, Nat.add(Nat.mul(Nat.sub(a, 1n), 1000000n), Nat.sub(b, 1n))), 0n)

def pair.k(a: Nat, b: Nat) -> Nat:
  Nat.add(2000000n, Nat.add(Nat.mul(a, 1000000n), b))

def is.pair(k: Nat) -> Bool:
  Nat.is_ge(k, 2000000n)

def pair.a(k: Nat) -> Nat:
  Nat.div(Nat.sub(k, 2000000n), 1000000n)

def pair.b(k: Nat) -> Nat:
  Nat.mod(Nat.sub(k, 2000000n), 1000000n)

def arr.h(isarr: Bool, f: Bool, u: Bool) -> Nat:
  match isarr f u:
    case True{} True{} v:
      990002n
    case True{} False{} True{}:
      990003n
    case a b c:
      0n

def tkey(T: S.Tm, +b: GB) -> Nat:
  match T:
    case S.Ref{k}:
      1n+k
    case S.Ap{q, S.Ref{j}, S.Ref{+c}}:
      arr.h(Nat.is_eq(j, gb.arrk(b)), Nat.is_eq(c, gb.f32k(b)), Nat.is_eq(c, gb.u32k(b)))
    case S.Ap{q, S.Ap{p, S.Ap{o, S.Ap{m, S.Ref{j}, qa}, qb}, A}, S.Lam{z, B}}:
      Bool.pick(Nat, Nat.is_eq(j, gb.sigk(b)), pair.h(tkey(A, b), tkey(B, b)), 0n)
    case o:
      0n

# a type's place: its key less one
def tk(T: S.Tm, b: GB) -> Nat:
  Nat.sub(tkey(T, b), 1n)

def tok.k(+sc: List<&2, Nat>, +k: Nat) -> Bool:
  Bool.or(K.has(sc, k), Bool.or(Nat.is_eq(k, 990001n), Nat.is_eq(k, 990002n)))

def tok.at(pair: Bool, +sc: List<&2, Nat>, +k: Nat) -> Bool:
  match pair:
    case True{}:
      Bool.and(tok.k(sc, pair.a(k)), tok.k(sc, pair.b(k)))
    case False{}:
      tok.k(sc, k)

# the key h is of a type whose values the lane has: a number's or a
# record's (sc), an array's, a pair's of those
def tok(sc: List<&2, Nat>, +h: Nat) -> Bool:
  match h:
    case 0n:
      False{}
    case 1n+k:
      tok.at(is.pair(k), sc, k)

# a def's type takes and answers such values only
def ty.ok(T: S.Tm, +b: GB, +sc: List<&2, Nat>) -> Bool:
  match T:
    case S.All{S.Q0{}, a, c}:
      ty.ok(c, b, sc)
    case S.All{q, a, c}:
      Bool.and(tok(sc, tkey(a, b)), ty.ok(c, b, sc))
    case o:
      tok(sc, tkey(o, b))

# Records
# -------
# A record of the number lane: a datatype with no parameter and one
# constructor of two live fields or more, each a number or such a
# record. In the number lane it is a C struct, passed and answered by
# value (R<k>, its fields f0, f1, ..): no node is made of it; the general
# code's node of it is opened and made at f<k> (unR<k>, bxR<k>).

# a constructor's fields' types: 1 + the datatype's place for a live
# field of a named type, 0 for a live field of another type
def fs.of(t: S.Tm) -> List<&2, Nat>:
  match t:
    case S.Sig{S.Q0{}, a, r}:
      fs.of(r)
    case S.Sig{q, S.Ref{j}, r}:
      Con{1n+j, fs.of(r)}
    case S.Sig{q, a, r}:
      Con{0n, fs.of(r)}
    case o:
      Nil{}

# those of a datatype's def with one constructor and no parameter; [0n] for any other
def rec.fs(v: S.Tm) -> List<&2, Nat>:
  match v:
    case S.Sig{q, S.Enu{ls}, S.Ap{r, S.Mat{lab, fs, S.Efq{}}, x}}:
      fs.of(fs)
    case o:
      [0n]

def in1(sc: List<&2, Nat>, h: Nat) -> Bool:
  match h:
    case 0n:
      False{}
    case 1n+j:
      K.has(sc, j)

type RO is Data:
  RK{+k: Nat}
  RF{+fs: List<&2, Nat>}
  RH{+h: Nat}

# RK: datatype k's fields are numbers or records; RF: so are these; RH: so is this one
def isrec(+f: Nat, op: RO, +bk: S.Book, +sc: List<&2, Nat>) -> Bool:
  match f op:
    case 0n o:
      False{}
    case 1n+n RK{k}:
      isrec(n, RF{rec.fs(K.body.at(bk, k))}, bk, sc)
    case 1n+n RF{Nil{}}:
      True{}
    case 1n+n RF{Con{h, r}}:
      Bool.and(isrec(n, RH{h}, bk, sc), isrec(n, RF{r}, bk, sc))
    case 1n+n RH{h}:
      Bool.and(Bool.not(Nat.is_eq(h, 0n)), Bool.or(in1(sc, h), isrec(n, RK{Nat.sub(h, 1n)}, bk, sc)))

def lives(cs: List<&2, E.CI>) -> Nat:
  match cs:
    case Con{E.CI{n, lab, fs}, Nil{}}:
      K.live.n(fs)
    case o:
      0n

# the records, in the order they are declared (a record's fields' records before it)
def recs.of(ts: List<&2, E.TI>, +bk: S.Book, +sc: List<&2, Nat>) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{E.TI{+k, cs}, r}:
      K.cons.if(Bool.and(Bool.not(K.has(sc, k)), Bool.and(Nat.is_ge(lives(cs), 2n), isrec(64n, RK{k}, bk, sc))), k, recs.of(r, bk, sc))

def rep(cs: List<&2, E.CI>, +k: Nat, r: List<&2, Nat>) -> List<&2, Nat>:
  match cs:
    case Nil{}:
      r
    case Con{c, t}:
      Con{k, rep(t, k, r)}

# each constructor's datatype (its def's place), in the order of the labels (from 10n)
def ltys.of(ts: List<&2, E.TI>) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{E.TI{+k, cs}, r}:
      rep(cs, k, ltys.of(r))

# What a type (a place k) is in the number lane: 1 a U32, 2 a Nat, 3 an
# F32, 4 an Array<F32>, 5 an Array<U32>, 6 a pair, 7 a record, 0 a
# datatype with no live field.
def kind(b: GB, +k: Nat) -> Nat:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      E.pkn(K.has(recs, k), 7n, E.pkn(is.pair(k), 6n, E.pkn(Nat.is_eq(k, 990001n), 4n, E.pkn(Nat.is_eq(k, 990002n), 5n,
        E.pkn(Nat.is_eq(k, f32k), 3n, E.pkn(Nat.is_eq(k, u32k), 1n, E.pkn(Nat.is_eq(k, natk), 2n, 0n)))))))

def pname(+k: Nat) -> String:
  "P" ++ Nat.show(pair.a(k)) ++ "_" ++ Nat.show(pair.b(k))

def cty.of(kd: Nat, +k: Nat) -> String:
  match kd:
    case 1n:
      "uint32_t"
    case 2n:
      "uint64_t"
    case 3n:
      "float"
    case 4n:
      "AF"
    case 5n:
      "AU"
    case 6n:
      pname(k)
    case 7n:
      "R" ++ Nat.show(k)
    case j:
      "uint32_t"

def cin.of(kd: Nat, +k: Nat) -> String:
  match kd:
    case 1n:
      "U"
    case 2n:
      "NUM"
    case 3n:
      "F"
    case 4n:
      "af_in"
    case 5n:
      "au_in"
    case 6n:
      "un" ++ pname(k)
    case 7n:
      "unR" ++ Nat.show(k)
    case j:
      "(uint32_t)NUM"

def cout.of(kd: Nat, +k: Nat) -> String:
  match kd:
    case 1n:
      "IMMU"
    case 3n:
      "FV"
    case 4n:
      "af_out"
    case 5n:
      "au_out"
    case 6n:
      "bx" ++ pname(k)
    case 7n:
      "bxR" ++ Nat.show(k)
    case j:
      "IMM"

# its value is a node in the general code (an array's handle, a pair, a record)
def boxed(b: GB, k: Nat) -> Bool:
  Nat.is_ge(kind(b, k), 4n)

# A number's C type in the number lane, by its Bend type (a def's place):
# a U32 is a uint32_t, a Nat a uint64_t (of 63 bits: N_M63), a datatype
# with no live field its constructor's number, a uint32_t.
# (an F32 a float, an array its handle, a pair and a record a struct)
def cty(b: GB, +k: Nat) -> String:
  cty.of(kind(b, k), k)

# what turns the general code's word into the number lane's number, and back
def cin(b: GB, +k: Nat) -> String:
  cin.of(kind(b, k), k)

def cout(b: GB, +k: Nat) -> String:
  cout.of(kind(b, k), k)

def rk.end(T: S.Tm) -> S.Tm:
  match T:
    case S.All{q, a, c}:
      rk.end(c)
    case o:
      o

# the type a def answers with: its key, or 0
def rk(T: S.Tm, b: GB) -> Nat:
  tkey(rk.end(T), b)

def rty.at(b: GB, r: Nat) -> String:
  match r:
    case 0n:
      "V"
    case 1n+k:
      cty(b, k)

def rty(T: S.Tm, +b: GB) -> String:
  rty.at(b, rk(T, b))

def rout.at(b: GB, r: Nat) -> String:
  match r:
    case 0n:
      ""
    case 1n+k:
      cout(b, k)

# a def's live parameters, typed; named: with their names (v<level>)
def tparams(T: S.Tm, +b: GB, +l: Nat, +sep: String, +named: Bool) -> K.Code:
  match T:
    case S.All{S.Q0{}, a, c}:
      tparams(c, b, 1n+l, sep, named)
    case S.All{q, a, c}:
      +k = tk(a, b)
      K.c4(K.t(sep), K.t(cty(b, k)), Bool.pick(K.Code, named, K.c2(K.t(" "), K.v(l)), K.CE{}), tparams(c, b, 1n+l, ", ", named))
    case o:
      K.CE{}

# the general code's words v<level> as the number lane's arguments
def wargs(T: S.Tm, +b: GB, +l: Nat, +sep: String) -> K.Code:
  match T:
    case S.All{S.Q0{}, a, c}:
      wargs(c, b, 1n+l, sep)
    case S.All{q, a, c}:
      +k = tk(a, b)
      K.c5(K.t(sep), K.t(cin(b, k)), K.t("("), K.c2(K.v(l), K.t(")")), wargs(c, b, 1n+l, ", "))
    case o:
      K.CE{}

# a task's words a[i] as the device's arguments
def dargs(T: S.Tm, +b: GB, +i: Nat, +sep: String) -> K.Code:
  match T:
    case S.All{S.Q0{}, a, c}:
      dargs(c, b, i, sep)
    case S.All{q, a, c}:
      +k = tk(a, b)
      K.c5(K.t(sep), K.t(cin(b, k)), K.t("(a["), K.c2(K.CN{i}, K.t("])")), dargs(c, b, 1n+i, ", "))
    case o:
      K.CE{}

# a task's frame: its call's arguments a<i>, typed
def fparams(T: S.Tm, +b: GB, +i: Nat) -> K.Code:
  match T:
    case S.All{S.Q0{}, a, c}:
      fparams(c, b, i)
    case S.All{q, a, c}:
      +k = tk(a, b)
      K.c5(K.t(cty(b, k)), K.t(" a"), K.CN{i}, K.t("; "), fparams(c, b, 1n+i))
    case o:
      K.CE{}

# a closure's fields as a task's arguments: a<i>, typed
def targs(T: S.Tm, +b: GB, +i: Nat) -> K.Code:
  match T:
    case S.All{S.Q0{}, a, c}:
      targs(c, b, i)
    case S.All{q, a, c}:
      +k = tk(a, b)
      K.c5(K.c4(K.t(cty(b, k)), K.t(" a"), K.CN{i}, K.t(" = (")), K.t(cty(b, k)), K.t(")p->f["), K.c2(K.CN{1n+i}, K.t("]; ")), targs(c, b, 1n+i))
    case o:
      K.CE{}

def gb.recs(b: GB) -> List<&2, Nat>:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      recs

def gb.isrec(b: GB, k: Nat) -> Bool:
  K.has(gb.recs(b), k)

# a record's C: its struct; unR, the general code's node of it taken
# apart (the node let go: freed where this was its one owner); bxR, a
# node made of it
def r.tyfs(fl: List<&2, Nat>, +b: GB, +i: Nat) -> K.Code:
  match fl:
    case Nil{}:
      K.CE{}
    case Con{h, r}:
      K.c5(K.t(cty(b, Nat.sub(h, 1n))), K.t(" f"), K.CN{i}, K.t("; "), r.tyfs(r, b, 1n+i))

def r.un1(rec: Bool, +b: GB, +j: Nat, +i: Nat) -> K.Code:
  match rec:
    case True{}:
      K.c5(K.t(cin(b, j)), K.t("(u ? p->f["), K.CN{i}, K.t("] : rdup(p->f["), K.c2(K.CN{i}, K.t("]))")))
    case False{}:
      K.c4(K.t(cin(b, j)), K.t("(p->f["), K.CN{i}, K.t("])"))

def r.unfs(fl: List<&2, Nat>, +b: GB, +i: Nat) -> K.Code:
  match fl:
    case Nil{}:
      K.CE{}
    case Con{+h, r}:
      K.c5(K.c3(K.t("r.f"), K.CN{i}, K.t(" = ")), r.un1(boxed(b, Nat.sub(h, 1n)), b, Nat.sub(h, 1n), i), K.t("; "), r.unfs(r, b, 1n+i), K.CE{})

def r.bxfs(fl: List<&2, Nat>, +b: GB, +i: Nat) -> K.Code:
  match fl:
    case Nil{}:
      K.CE{}
    case Con{h, r}:
      K.c5(K.c3(K.t("n_->f["), K.CN{i}, K.t("] = ")), K.t(cout(b, Nat.sub(h, 1n))), K.c3(K.t("(r.f"), K.CN{i}, K.t("); ")), r.bxfs(r, b, 1n+i), K.CE{})

# mk's parameters: T0 f0, T1 f1, ..
def r.mkps(fl: List<&2, Nat>, +b: GB, +i: Nat, +sep: String) -> K.Code:
  match fl:
    case Nil{}:
      K.CE{}
    case Con{h, r}:
      K.c5(K.t(sep), K.t(cty(b, Nat.sub(h, 1n))), K.t(" f"), K.CN{i}, r.mkps(r, b, 1n+i, ", "))

# for each field i: <l>i<m>i<r>
def r.each(fl: List<&2, Nat>, +i: Nat, +l: String, +m: String, +r: String) -> K.Code:
  match fl:
    case Nil{}:
      K.CE{}
    case Con{h, t}:
      K.c5(K.t(l), K.CN{i}, K.t(m), K.c2(K.CN{i}, K.t(r)), r.each(t, 1n+i, l, m, r))

# a record's struct, and mk<name>, the record of its fields
def rdef.ty(+nm: String, +b: GB, +fl: List<&2, Nat>) -> K.Code:
  K.c2(K.c5(K.t("typedef struct "), K.t(nm), K.t(" { "), r.tyfs(fl, b, 0n), K.c3(K.t("} "), K.t(nm), K.t(";\n"))),
    K.c5(K.c5(K.t("BB_FN "), K.t(nm), K.t(" mk"), K.t(nm), K.t("(")), r.mkps(fl, b, 0n, ""), K.c3(K.t(") { "), K.t(nm), K.t(" r; ")), r.each(fl, 0n, "r.f", " = f", "; "), K.t("return r; }\n")))

# its words: wput writes them, field by field, wget reads them (a task's
# arguments and answer: rt/runtime.c, rt/gpu_head.cu)
def rdef.w(+nm: String, +fl: List<&2, Nat>) -> K.Code:
  K.c2(K.c5(K.t("BB_FN V* wput(V* w, "), K.t(nm), K.t(" r) { "), r.each(fl, 0n, "w = wput(w, r.f", "); (void)", ";"), K.t("return w; }\n")),
    K.c5(K.t("BB_FN const V* wget(const V* w, "), K.t(nm), K.t("* r, void* const* bk) { "), r.each(fl, 0n, "w = wget(w, &r->f", ", bk); (void)", ";"), K.t("return w; }\n")))

# the general code's node of it taken apart (unR; the node let go: freed
# where this was its one owner), and a node made of it (bxR)
def rdef.host(+nm: String, +b: GB, +fl: List<&2, Nat>) -> K.Code:
  K.c2(K.c5(K.c5(K.t("static "), K.t(nm), K.t(" un"), K.t(nm), K.t("(V v) { N* p = P(v); int u = uniq(v); ")), K.t(nm), K.t(" r; "), r.unfs(fl, b, 0n), K.t("if (u) node_free(p); else unshare(v); return r; }\n")),
    K.c5(K.c5(K.t("static V bx"), K.t(nm), K.t("("), K.t(nm), K.t(" r) { N* n_ = node(0, ")), K.CN{List.length(&2, Nat, fl)}, K.t("); "), r.bxfs(fl, b, 0n), K.t("return (V)n_; }\n")))

# a `!`'s argument as the expansion has it (its arrays' handles their
# tokens), and its answer back (rt/runtime.c)
def rdef.x(+nm: String, +fl: List<&2, Nat>) -> K.Code:
  K.c2(K.c5(K.c5(K.t("static inline OVL "), K.t(nm), K.t(" xtok("), K.t(nm), K.t(" r) { ")), r.each(fl, 0n, "r.f", " = xtok(r.f", "); "), K.t("return r; }\n"), K.CE{}, K.CE{}),
    K.c5(K.c5(K.t("static inline OVL "), K.t(nm), K.t(" xuntok("), K.t(nm), K.t(" r) { ")), r.each(fl, 0n, "r.f", " = xuntok(r.f", "); "), K.t("return r; }\n"), K.CE{}, K.CE{}))

# A record's C. On the host: its struct, unR and bxR, and, where the
# program has the GPU lane, its words and its tokens. On the device
# (dev): its struct and its words.
def rdef.nm(dev: Bool, +nm: String, +b: GB, +fl: List<&2, Nat>) -> K.Code:
  match dev:
    case True{}:
      K.c2(rdef.ty(nm, b, fl), rdef.w(nm, fl))
    case False{}:
      K.c5(rdef.ty(nm, b, fl), rdef.host(nm, b, fl), K.t("#ifdef BB_GPU\n"), K.c2(rdef.w(nm, fl), rdef.x(nm, fl)), K.t("#endif\n"))

def rdef(+dev: Bool, +b: GB, +k: Nat, +fl: List<&2, Nat>) -> K.Code:
  rdef.nm(dev, cty(b, k), b, fl)

# A pair's C: its struct (as a record's: f0, f1), and mkp, the pair of
# two values, which C picks by their types.
def pdef(+dev: Bool, +b: GB, +k: Nat) -> K.Code:
  K.c2(rdef(dev, b, k, [1n+pair.a(k), 1n+pair.b(k)]),
    K.c5(K.c5(K.t("BB_FN "), K.t(cty(b, k)), K.t(" mkp("), K.t(cty(b, pair.a(k))), K.t(" a, ")), K.t(cty(b, pair.b(k))), K.t(" b) { "), K.t(cty(b, k)), K.t(" r; r.f0 = a; r.f1 = b; return r; }\n")))

def pdefs(ks: List<&2, Nat>, +dev: Bool, +b: GB) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{k, r}:
      K.c2(pdefs(r, dev, b), pdef(dev, b, k))

def pk.add(+h: Nat, +acc: List<&2, Nat>) -> List<&2, Nat>:
  match h:
    case 0n:
      acc
    case 1n+k:
      Bool.pick(List<&2, Nat>, is.pair(k), K.add1(acc, k), acc)

# the pairs a def's type names
def sig.pairs(T: S.Tm, +b: GB, acc: List<&2, Nat>) -> List<&2, Nat>:
  match T:
    case S.All{S.Q0{}, a, c}:
      sig.pairs(c, b, acc)
    case S.All{q, a, c}:
      sig.pairs(c, b, pk.add(tkey(a, b), acc))
    case o:
      pk.add(tkey(o, b), acc)

def rdefs(ks: List<&2, Nat>, +dev: Bool, +b: GB) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, r}:
      K.c2(rdef(dev, b, k, rec.fs(K.body.at(gb.bk(b), k))), rdefs(r, dev, b))

# How many words a value of a type is (rdef.w): a number and an array
# one, a record and a pair the sum of their fields'.
type WO is Data:
  WK{+k: Nat}
  WF{+fs: List<&2, Nat>}

def w.fs(kd: Nat, +k: Nat, +b: GB) -> List<&2, Nat>:
  match kd:
    case 6n:
      [1n+pair.a(k), 1n+pair.b(k)]
    case 7n:
      rec.fs(K.body.at(gb.bk(b), k))
    case j:
      Nil{}

def wsz(+f: Nat, op: WO, +b: GB) -> Nat:
  match f op:
    case 0n o:
      1n
    case 1n+n WK{+k}:
      Nat.max(1n, wsz(n, WF{w.fs(kind(b, k), k, b)}, b))
    case 1n+n WF{Nil{}}:
      0n
    case 1n+n WF{Con{h, r}}:
      Nat.add(wsz(n, WK{Nat.sub(h, 1n)}, b), wsz(n, WF{r}, b))

# the words of a def's live parameters, and of its answer
def w.args(T: S.Tm, +b: GB) -> Nat:
  match T:
    case S.All{S.Q0{}, a, c}:
      w.args(c, b)
    case S.All{q, a, c}:
      Nat.add(wsz(64n, WK{tk(a, b)}, b), w.args(c, b))
    case o:
      0n

def w.res(T: S.Tm, +b: GB) -> Nat:
  wsz(64n, WK{tk(rk.end(T), b)}, b)

def gb.ars(b: GB) -> List<&2, Nat>:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      ars

# Where a def's code is being written. mode: 0 for the device, 1 the
# expansion. self: the def. pl: the levels of its live parameters.
# forky: the defs that fork; loopy: those that loop.
type DX is Data:
  DX{+g: K.GX, +mode: Nat, +self: Nat, +pl: List<&2, Nat>, +forky: List<&2, Nat>, +loopy: List<&2, Nat>, +recs: List<&2, Nat>, +ltys: List<&2, Nat>}

def dx.g(x: DX) -> K.GX:
  match x:
    case DX{g, mode, self, pl, forky, loopy, recs, ltys}:
      g

def dx.d(x: DX) -> Nat:
  K.gx.d(dx.g(x))

def dx.mode(x: DX) -> Nat:
  match x:
    case DX{g, mode, self, pl, forky, loopy, recs, ltys}:
      mode

def dx.self(x: DX) -> Nat:
  match x:
    case DX{g, mode, self, pl, forky, loopy, recs, ltys}:
      self

def dx.pl(x: DX) -> List<&2, Nat>:
  match x:
    case DX{g, mode, self, pl, forky, loopy, recs, ltys}:
      pl

def dx.forky(x: DX) -> List<&2, Nat>:
  match x:
    case DX{g, mode, self, pl, forky, loopy, recs, ltys}:
      forky

def dx.loopy(x: DX) -> List<&2, Nat>:
  match x:
    case DX{g, mode, self, pl, forky, loopy, recs, ltys}:
      loopy

def rec.pick(recs: List<&2, Nat>, +t: Nat) -> Nat:
  Bool.pick(Nat, K.has(recs, t), 1n+t, 0n)

# 1 + the datatype of the constructor with label k, where it is a record
# of the number lane (a struct), else 0
def dx.rec(x: DX, k: Nat) -> Nat:
  match x:
    case DX{g, mode, self, pl, forky, loopy, recs, ltys}:
      rec.pick(recs, Maybe.default(&2, Nat, List.get(&2, Nat, ltys, Nat.sub(k, 10n)), 999999n))

def dx.up(x: DX) -> DX:
  match x:
    case DX{g, mode, self, pl, forky, loopy, recs, ltys}:
      DX{K.gx.up(g), mode, self, pl, forky, loopy, recs, ltys}

def dx.ups(n: Nat, x: DX) -> DX:
  match n:
    case 0n:
      x
    case 1n+p:
      dx.ups(p, dx.up(x))

def fuel() -> Nat:
  100000n

# Expressions
# -----------

# a def's function: d<k> on the device, x<k> in the expansion, n<k> in the CPU's number lane
def pfx(mode: Nat) -> String:
  match mode:
    case 0n:
      "d"
    case 1n:
      "x"
    case m:
      "n"

def call.if(ok: Bool, +p: String, j: Nat, cs: List<&2, K.Code>) -> K.Code:
  match ok:
    case True{}:
      K.c5(K.t(p), K.CN{j}, K.t("("), K.args.code(cs), K.t(")"))
    case False{}:
      K.CX{}

# a call of def j on cs, which must be all its live arguments (in the
# expansion, of a def that is a task there: tk<j>)
def call.code(+x: DX, +j: Nat, +cs: List<&2, K.Code>) -> K.Code:
  call.if(Nat.is_eq(List.length(&2, K.Code, cs), K.gx.ar(dx.g(x), j)), Bool.pick(String, Bool.and(Nat.is_eq(dx.mode(x), 1n), K.has(dx.loopy(x), j)), "tk", pfx(dx.mode(x))), j, cs)

# Every mode has numbers as they are, each of its C type (the general
# code's words, a number marked odd, are met where a `!` starts and
# ends: bb_in, bb_out).
def tagged(mode: Nat) -> Bool:
  False{}

# how a local is declared
def dw(mode: Nat) -> K.Code:
  Bool.pick(K.Code, tagged(mode), K.t("V "), K.t("LET "))

# the spine's arguments xs (variables at depth d0) as new locals from level l
def rens(xs: List<&2, S.Arg>, +d0: Nat, +l: Nat, +mode: Nat) -> K.Code:
  match xs:
    case Nil{}:
      K.CE{}
    case Con{S.Arg{q, x}, r}:
      K.c2(Bool.pick(K.Code, K.live(q), K.c5(dw(mode), K.v(l), K.t(" = "), K.v(K.arg.lvl(S.Arg{q, x}, d0)), K.t("; ")), K.CE{}), rens(r, d0, 1n+l, mode))

# a constructor with no live field, by its number
def tk.imm(mode: Nat, +n: Nat) -> K.Code:
  Bool.pick(K.Code, tagged(mode), K.c3(K.t("IMM("), K.CN{n}, K.t(")")), K.c3(K.t("((uint32_t)"), K.CN{n}, K.t(")")))

def tk.zero(mode: Nat) -> K.Code:
  Bool.pick(K.Code, tagged(mode), K.t("IMM(0)"), K.t("((uint64_t)0)"))

def tk.succ(mode: Nat, +c: K.Code) -> K.Code:
  Bool.pick(K.Code, tagged(mode), K.c3(K.t("SUCC("), c, K.t(")")), K.c3(K.t("N_SUCC("), c, K.t(")")))

def tk.pred(mode: Nat, +c: K.Code) -> K.Code:
  Bool.pick(K.Code, tagged(mode), K.c3(K.t("PRED("), c, K.t(")")), K.c3(K.t("N_PRED("), c, K.t(")")))

# a scrutinee as its constructor's number
def tk.num(mode: Nat, +c: K.Code) -> K.Code:
  Bool.pick(K.Code, tagged(mode), K.c3(K.t("NUM("), c, K.t(")")), c)

# a U32 written out: n is its number + 1
def u32.lit(mode: Nat, +m: Nat) -> K.Code:
  Bool.pick(K.Code, tagged(mode), K.c3(K.t("IMMU("), K.CN{m}, K.t("u)")), K.c3(K.t("((uint32_t)"), K.CN{m}, K.t("u)")))

def u32.code(mode: Nat, n: Nat) -> K.Code:
  match n:
    case 0n:
      K.CX{}
    case 1n+m:
      u32.lit(mode, m)

# an F32 written out: n is its bits + 1; FB(bits) is the float
def f32.lit(mode: Nat, +m: Nat) -> K.Code:
  Bool.pick(K.Code, tagged(mode), K.c3(K.t("IMMU("), K.CN{m}, K.t("u)")), K.c3(K.t("FB("), K.CN{m}, K.t("u)")))

def f32.code(mode: Nat, n: Nat) -> K.Code:
  match n:
    case 0n:
      K.CX{}
    case 1n+m:
      f32.lit(mode, m)

# F32's constructor is kind 5 here: a float written out, not a U32
def li.f32(f: Bool, li: K.LI) -> K.LI:
  match f li:
    case True{} K.LI{kind, tag, nl, pr}:
      K.LI{5n, tag, nl, pr}
    case False{} l:
      l

type XO is Data:
  XE{+x: DX, +t: S.Tm}
  XP{+x: DX, +h: S.Tm, +xs: List<&2, S.Arg>}
  XR{+x: DX, +j: Nat, +cs: K.Code}
  XA{+x: DX, +xs: List<&2, S.Arg>}
  XC{+x: DX, +li: K.LI, +p: S.Tm}
  XK{+x: DX, +k: Nat, +rk: Nat, +p: S.Tm}
  XF{+x: DX, +ts: List<&2, S.Tm>}

# A term as a C expression of one word, or CX: a variable, a number, a
# constructor with no live field, a call of a def on all its arguments.
def ex(+f: Nat, op: XO) -> K.Code:
  match f op:
    case 0n o:
      K.CX{}
    case 1n+n XE{x, S.Var{i}}:
      K.v(Nat.sub(Nat.sub(dx.d(x), 1n), i))
    case 1n+n XE{x, S.Ann{a, T}}:
      ex(n, XE{x, a})
    case 1n+n XE{x, S.Let{S.Q0{}, a, b}}:
      ex(n, XE{dx.up(x), b})
    case 1n+n XE{x, S.Ref{j}}:
      ex(n, XR{x, j, K.CE{}})
    case 1n+n XE{x, S.Ap{q, a, b}}:
      ex(n, XP{x, S.head(a), S.args(S.Ap{q, a, b}, Nil{})})
    case 1n+n XP{x, S.Ref{j}, xs}:
      ex(n, XR{x, j, ex(n, XA{x, xs})})
    case 1n+n XP{x, h, xs}:
      K.CX{}
    case 1n+n XR{x, j, cs}:
      call.code(x, j, K.unl(cs))
    case 1n+n XA{x, Nil{}}:
      K.CE{}
    case 1n+n XA{x, Con{S.Arg{S.Q0{}, a}, r}}:
      ex(n, XA{x, r})
    case 1n+n XA{x, Con{S.Arg{q, a}, r}}:
      K.lst(ex(n, XE{x, a}), ex(n, XA{x, r}))
    case 1n+n XE{x, S.Tup{q, S.Lab{k}, p}}:
      ex(n, XK{x, k, dx.rec(x, k), p})
    case 1n+n XK{x, k, 0n, p}:
      ex(n, XC{x, li.f32(Nat.is_eq(k, K.gx.bl(dx.g(x), 13n)), K.gx.li(dx.g(x), k)), p})
    case 1n+n XK{x, k, 1n+ty, p}:
      K.c3(Bool.pick(K.Code, Nat.is_eq(ty, K.gx.bl(dx.g(x), 10n)), K.t("mkp("), K.c3(K.t("mkR"), K.CN{ty}, K.t("("))), K.args.code(K.unl(ex(n, XF{x, K.pay.live(p)}))), K.t(")"))
    case 1n+n XF{x, Nil{}}:
      K.CE{}
    case 1n+n XF{x, Con{t, r}}:
      K.lst(ex(n, XE{x, t}), ex(n, XF{x, r}))
    case 1n+n XC{x, K.LI{1n, tag, nl, pr}, p}:
      tk.zero(dx.mode(x))
    case 1n+n XC{x, K.LI{2n, tag, nl, pr}, S.Tup{q, a, e}}:
      tk.succ(dx.mode(x), ex(n, XE{x, a}))
    case 1n+n XC{x, K.LI{3n, tag, nl, pr}, S.Tup{q, w, e}}:
      u32.code(dx.mode(x), K.word.lit(w, K.gx.bl(dx.g(x), 3n), K.gx.bl(dx.g(x), 4n)))
    case 1n+n XC{x, K.LI{4n, tag, nl, pr}, p}:
      ex(n, XE{x, K.hd.tm(K.pay.live(p))})
    case 1n+n XC{x, K.LI{5n, tag, nl, pr}, S.Tup{q, w, e}}:
      f32.code(dx.mode(x), K.word.lit(w, K.gx.bl(dx.g(x), 3n), K.gx.bl(dx.g(x), 4n)))
    case 1n+n XC{x, K.LI{0n, tag, 0n, False{}}, p}:
      tk.imm(dx.mode(x), tag)
    case 1n+n XC{x, li, p}:
      K.CX{}
    case 1n+n XE{x, S.Lab{k}}:
      tk.imm(dx.mode(x), k)
    case 1n+n XE{x, o}:
      K.CX{}

# Calls that may fork
# -------------------

# the task a call of def j is: tk<j> (plan.f writes it)
def task(+j: Nat, +cs: List<&2, K.Code>) -> K.Code:
  K.c5(K.t("tk"), K.CN{j}, K.t("("), K.args.code(cs), K.t(")"))

def xcall(j: Nat, cs: List<&2, K.Code>) -> K.Code:
  K.c5(K.t("x"), K.CN{j}, K.t("("), K.args.code(cs), K.t(")"))

# How the expansion takes a call of def j on n arguments: 2 it goes on
# into it (j forks), 1 it is a task (dx.loopy: the defs that are tasks
# there), 0 it runs it here (x<j>).
def xkind(+x: DX, +j: Nat, n: Nat) -> Nat:
  Bool.pick(Nat, Bool.not(Nat.is_eq(n, K.gx.ar(dx.g(x), j))), 0n, Bool.pick(Nat, K.has(dx.forky(x), j), 2n, Bool.pick(Nat, K.has(dx.loopy(x), j), 1n, 0n)))

# pos 0: a parallel let's call, a task once g_lanes are side by side
def xc.j(kind: Nat, pos: Nat, x: DX, +j: Nat, +cs: List<&2, K.Code>, t: S.Tm) -> K.Code:
  match kind pos:
    case 2n 0n:
      K.c5(K.t("(g_width >= g_lanes ? "), task(j, cs), K.t(" : "), xcall(j, cs), K.t(")"))
    case k p:
      ex(fuel(), XE{x, t})

def xc.at(+x: DX, +j: Nat, +cs: List<&2, K.Code>, t: S.Tm, pos: Nat) -> K.Code:
  xc.j(xkind(x, j, List.length(&2, K.Code, cs)), pos, x, j, cs, t)

def xc.ap(+x: DX, h: S.Tm, xs: List<&2, S.Arg>, t: S.Tm, pos: Nat) -> K.Code:
  match h:
    case S.Ref{j}:
      xc.at(x, j, K.unl(ex(fuel(), XA{x, xs})), t, pos)
    case o:
      ex(fuel(), XE{x, t})

def xc1(f: Nat, +x: DX, t: S.Tm, pos: Nat) -> K.Code:
  match f t:
    case 0n o:
      K.CX{}
    case 1n+n S.Ann{a, T}:
      xc1(n, x, a, pos)
    case 1n+n S.Let{S.Q0{}, a, b}:
      xc1(n, dx.up(x), b, pos)
    case 1n+n S.Ap{q, a, b}:
      xc.ap(x, S.head(a), S.args(S.Ap{q, a, b}, Nil{}), S.Ap{q, a, b}, pos)
    case 1n+n S.Ref{j}:
      xc.ap(x, S.Ref{j}, Nil{}, S.Ref{j}, pos)
    case 1n+n o:
      ex(fuel(), XE{x, o})

def xc.m(mode: Nat, x: DX, t: S.Tm, pos: Nat) -> K.Code:
  match mode:
    case 1n:
      xc1(100n, x, t, pos)
    case m:
      ex(fuel(), XE{x, t})

# The code of a term where a call may be handed over: a parallel let's
# call (pos 0), a let's value or an answer (pos 1). On the device it is
# the expression.
def xc(+x: DX, t: S.Tm, pos: Nat) -> K.Code:
  xc.m(dx.mode(x), x, t, pos)

# Answers
# -------

# in the expansion, after a call: it met a task with no answer yet, so
# the def answers at once (z_, nothing: what it answers is not used)
def pend1(mode: Nat, l: Nat) -> K.Code:
  match mode:
    case 1n:
      K.t("if (g_pend) return z_; ")
    case k:
      K.CE{}

def tmps(cs: List<&2, K.Code>, +i: Nat, +mode: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CE{}
    case Con{c, r}:
      K.c5(K.c2(dw(mode), K.t("n")), K.CN{i}, K.t(" = "), K.c2(c, K.t("; ")), tmps(r, 1n+i, mode))

def asg(pl: List<&2, Nat>, +i: Nat) -> K.Code:
  match pl:
    case Nil{}:
      K.CE{}
    case Con{l, r}:
      K.c5(K.v(l), K.t(" = n"), K.CN{i}, K.t("; "), asg(r, 1n+i))

# a def's call of itself as its answer goes round its loop
def tail.go(loop: Bool, +x: DX, cs: List<&2, K.Code>, t: S.Tm) -> K.Code:
  match loop:
    case True{}:
      K.c5(K.t("{ "), tmps(cs, 0n, dx.mode(x)), pend1(dx.mode(x), 0n), asg(dx.pl(x), 0n), K.t("continue; } "))
    case False{}:
      K.c3(K.t("return "), xc(x, t, 1n), K.t("; "))

def tail.at(+x: DX, +j: Nat, +cs: List<&2, K.Code>, t: S.Tm) -> K.Code:
  tail.go(Bool.and(Nat.is_eq(j, dx.self(x)), Nat.is_eq(List.length(&2, K.Code, cs), K.gx.ar(dx.g(x), j))), x, cs, t)

def tail(+x: DX, j: Nat, xs: List<&2, S.Arg>, t: S.Tm) -> K.Code:
  tail.at(x, j, K.unl(ex(fuel(), XA{x, xs})), t)

# Parallel lets
# -------------

# In the expansion a call that met a task with no answer yet has set
# g_pend, and what it answered is not used: the def answers at once
# (z_, nothing). A parallel let's calls are each expanded whatever the
# ones before met (p<d>_ keeps what they met), so a round has the tasks
# of all of them.
def pend.keep(mode: Nat, +d: Nat) -> K.Code:
  match mode:
    case 1n:
      K.c3(K.t("p"), K.CN{d}, K.t("_ |= g_pend; g_pend = 0; "))
    case k:
      K.CE{}

def comps.code(cs: List<&2, S.Tm>, +x: DX, +l: Nat, +d: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CE{}
    case Con{c, r}:
      K.c5(K.c3(dw(dx.mode(x)), K.v(l), K.t(" = ")), xc(x, c, 0n), K.t("; "), pend.keep(dx.mode(x), d), comps.code(r, x, 1n+l, d))

def par.open(mode: Nat, m: Nat, +d: Nat) -> K.Code:
  match mode:
    case 1n:
      K.c5(K.t("g_width *= "), K.CN{m}, K.t("; int p"), K.CN{d}, K.t("_ = 0; "))
    case k:
      K.CE{}

def par.close(mode: Nat, +m: Nat, +d: Nat) -> K.Code:
  match mode:
    case 1n:
      K.c5(K.t("g_width /= "), K.CN{m}, K.t("; if (p"), K.CN{d}, K.t("_) { g_pend = 1; return z_; } "))
    case k:
      K.CE{}

# Forks on the CPU
# ----------------
# Mode 2, the number lane on the host: a parallel let asks the runtime
# (rt_seq) whether to fork. Where not, its calls are plain calls, one
# after the other. Where so, each later call that is a def on all its
# arguments (12 at most) becomes a task (its arguments are numbers, taken
# before the fork), the first runs here, and the tasks are joined.

def none(c: K.Code) -> Bool:
  match c:
    case K.CE{}:
      True{}
    case o:
      False{}

def vcast(cs: List<&2, K.Code>) -> List<&2, K.Code>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, r}:
      Con{K.c3(K.t("(V)("), c, K.t(")")), vcast(r)}

# a task's frame gets the call's arguments: fr<i>.a<a> = c;
def fsets(cs: List<&2, K.Code>, +a: Nat, +i: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CE{}
    case Con{c, r}:
      K.c5(K.c5(K.t("fr"), K.CN{i}, K.t(".a"), K.CN{a}, K.t(" = ")), c, K.t("; "), fsets(r, 1n+a, i), K.CE{})

def thunk.go(ok: Bool, +j: Nat, cs: List<&2, K.Code>, +i: Nat) -> K.Code:
  match ok:
    case True{}:
      K.c5(K.c5(K.t("F"), K.CN{j}, K.t(" fr"), K.CN{i}, K.t("; ")), fsets(cs, 0n, i), K.c5(K.t("forkf_(&fr"), K.CN{i}, K.t(".t, r"), K.CN{j}, K.t("); ")), K.CE{}, K.CE{})
    case False{}:
      K.CE{}

def thunk.at(x: DX, +j: Nat, +cs: List<&2, K.Code>, i: Nat) -> K.Code:
  thunk.go(Nat.is_eq(List.length(&2, K.Code, cs), K.gx.ar(dx.g(x), j)), j, cs, i)

def thunk.ap(+x: DX, h: S.Tm, xs: List<&2, S.Arg>, i: Nat) -> K.Code:
  match h:
    case S.Ref{j}:
      thunk.at(x, j, K.unl(ex(fuel(), XA{x, xs})), i)
    case o:
      K.CE{}

# the task a call is (its frame, the i-th of its parallel let, filled and forked), or nothing where t is no call of a def on all its arguments
def thunk(f: Nat, +x: DX, t: S.Tm, i: Nat) -> K.Code:
  match f t:
    case 0n o:
      K.CE{}
    case 1n+n S.Ann{a, T}:
      thunk(n, x, a, i)
    case 1n+n S.Let{S.Q0{}, a, b}:
      thunk(n, dx.up(x), b, i)
    case 1n+n S.Ap{q, a, b}:
      thunk.ap(x, S.head(a), S.args(S.Ap{q, a, b}, Nil{}), i)
    case 1n+n S.Ref{j}:
      thunk.ap(x, S.Ref{j}, Nil{}, i)
    case 1n+n o:
      K.CE{}

def pdecl(cs: List<&2, S.Tm>, +x: DX, +l: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CE{}
    case Con{c, r}:
      K.c5(K.t("TYPEOF("), ex(fuel(), XE{x, c}), K.t(") "), K.c2(K.v(l), K.t("; ")), pdecl(r, x, 1n+l))

def pseq(cs: List<&2, S.Tm>, +x: DX, +l: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CE{}
    case Con{c, r}:
      K.c5(K.v(l), K.t(" = "), ex(fuel(), XE{x, c}), K.t("; "), pseq(r, x, 1n+l))

# the later calls' tasks, the last first
def pforks(cs: List<&2, S.Tm>, +x: DX, +j: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CE{}
    case Con{c, r}:
      K.c2(pforks(r, x, 1n+j), thunk(100n, x, c, j))

def pjoin1(no: Bool, +x: DX, c: S.Tm, +j: Nat) -> K.Code:
  match no:
    case True{}:
      K.c2(ex(fuel(), XE{x, c}), K.t("; "))
    case False{}:
      K.c5(K.t("(joinf_(&fr"), K.CN{j}, K.t(".t), fr"), K.CN{j}, K.t(".res); "))

def pjoins(cs: List<&2, S.Tm>, +x: DX, +j: Nat, +d: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CE{}
    case Con{+c, r}:
      K.c4(K.v(Nat.add(d, j)), K.t(" = "), pjoin1(none(thunk(100n, x, c, j)), x, c, j), pjoins(r, x, 1n+j, d))

def pcpu(cs: List<&2, S.Tm>, +x: DX, +m: Nat, +d: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CX{}
    case Con{+c, +r}:
      K.c5(K.c5(K.t("int s"), K.CN{d}, K.t("_ = rt_seq(); "), pdecl(Con{c, r}, x, d), K.c3(K.t("if (likely(s"), K.CN{d}, K.t("_)) { "))),
        pseq(Con{c, r}, x, d), K.t("} else { "),
        K.c4(pforks(r, x, 1n), K.c4(K.v(d), K.t(" = "), ex(fuel(), XE{x, c}), K.t("; ")), pjoins(r, x, 1n, d), K.t("} ")), K.CE{})

# a parallel let's calls: on the device and in the expansion one after
# the other (the expansion counts the lanes); on the CPU, forked
def par.code(mode: Nat, +cs: List<&2, S.Tm>, +x: DX, +m: Nat) -> K.Code:
  match mode:
    case 2n:
      pcpu(cs, x, m, dx.d(x))
    case k:
      K.c3(par.open(dx.mode(x), m, dx.d(x)), comps.code(cs, x, dx.d(x), dx.d(x)), par.close(dx.mode(x), m, dx.d(x)))

# Statements
# ----------

type SO is Data:
  ST{+x: DX, +t: S.Tm}
  SP{+x: DX, +h: S.Tm, +xs: List<&2, S.Arg>, +t: S.Tm}
  SL{+x: DX, +cs: List<&2, S.Tm>, +b: S.Tm, +m: Nat}
  SQ{+tree: Bool, +x: DX, +h: S.Tm, +xs: List<&2, S.Arg>}
  SM{+x: DX, +li: K.LI, +c: S.Tm, +s: K.Code, +later: List<&2, S.Arg>, +d0: Nat}
  SW{+x: DX, +c: S.Tm, +s: K.Code, +later: List<&2, S.Arg>, +d0: Nat}
  SV{+x: DX, +li: K.LI, +h: S.Tm, +m: S.Tm, +s: K.Code, +later: List<&2, S.Arg>, +d0: Nat}
  SA{+x: DX, +kind: Nat, +arm: S.Tm, +s: K.Code, +later: List<&2, S.Arg>, +d0: Nat}
  S2{+x: DX, +l1: K.LI, +l2: K.LI, +h1: S.Tm, +h2: S.Tm, +s: K.Code, +later: List<&2, S.Arg>, +d0: Nat}
  SR{+rk: Nat, +x: DX, +li: K.LI, +c: S.Tm, +s: K.Code, +later: List<&2, S.Arg>, +d0: Nat}
  SF{+x: DX, +i: Nat, +arm: S.Tm, +s: K.Code, +later: List<&2, S.Arg>, +d0: Nat}

# A def's body as C statements that end in `return` or, for a call of
# itself, `continue`: lets, a match on a Nat (if) or on a datatype with
# no live field (switch), a parallel let, an answer. CX inside where the
# body is anything else.
def st(+f: Nat, op: SO) -> K.Code:
  match f op:
    case 0n o:
      K.CX{}
    case 1n+n ST{x, S.Ann{a, T}}:
      st(n, ST{x, a})
    case 1n+n ST{x, S.Let{S.Q0{}, a, b}}:
      st(n, ST{dx.up(x), b})
    case 1n+n ST{x, S.Let{q, a, b}}:
      K.c5(K.c3(dw(dx.mode(x)), K.v(dx.d(x)), K.t(" = ")), xc(x, a, 1n), K.t("; "), pend1(dx.mode(x), dx.d(x)), st(n, ST{dx.up(x), b}))
    case 1n+n ST{x, S.Ap{q, a, b}}:
      st(n, SP{x, S.head(a), S.args(S.Ap{q, a, b}, Nil{}), S.Ap{q, a, b}})
    case 1n+n ST{x, t}:
      K.c3(K.t("return "), xc(x, t, 1n), K.t("; "))
    case 1n+n SP{x, S.Prj{h}, Con{S.Arg{q, S.Tup{r, a, b}}, Nil{}}, t}:
      st(n, SL{x, K.comps(K.par.n(h), S.Tup{r, a, b}), K.par.b(h), K.par.n(h)})
    case 1n+n SP{x, S.Ref{j}, xs, t}:
      tail(x, j, xs, t)
    case 1n+n SP{x, h, xs, t}:
      st(n, SQ{Bool.and(K.is.tree(h), K.all.vars(xs)), x, h, xs})
    case 1n+n SL{x, Nil{}, b, m}:
      K.CX{}
    case 1n+n SL{x, cs, b, m}:
      K.c2(par.code(dx.mode(x), cs, x, m), st(n, ST{dx.ups(m, x), b}))
    case 1n+n SQ{False{}, x, h, xs}:
      K.CX{}
    case 1n+n SQ{True{}, x, h, xs}:
      K.c2(rens(List.take(&2, S.Arg, xs, K.pre.n(h)), dx.d(x), dx.d(x), dx.mode(x)),
        st(n, SR{dx.rec(x, K.first.lab(K.lams.b(h))), dx.ups(K.pre.n(h), x), K.gx.li(dx.g(x), K.first.lab(K.lams.b(h))), K.chain.of(K.lams.b(h)),
          K.v(K.arg.lvl(Maybe.default(&2, S.Arg, List.get(&2, S.Arg, xs, K.pre.n(h)), S.Arg{S.Q1{}, S.Rfl{}}), dx.d(x))),
          List.drop(&2, S.Arg, xs, Nat.add(1n, K.pre.n(h))), dx.d(x)}))
    case 1n+n SR{0n, x, li, c, s, later, d0}:
      st(n, SM{x, li, c, s, later, d0})
    case 1n+n SR{1n+ty, x, li, S.Mat{k, h, e}, s, later, d0}:
      st(n, SF{x, 0n, h, s, later, d0})
    case 1n+n SR{r, x, li, c, s, later, d0}:
      K.CX{}
    case 1n+n SF{x, i, S.Prj{S.Lam{S.Q0{}, b}}, s, later, d0}:
      st(n, SF{dx.up(x), i, b, s, later, d0})
    case 1n+n SF{x, i, S.Prj{S.Lam{q, b}}, s, later, d0}:
      K.c5(K.c3(dw(dx.mode(x)), K.v(dx.d(x)), K.t(" = (")), s, K.t(").f"), K.c2(K.CN{i}, K.t("; ")), st(n, SF{dx.up(x), 1n+i, b, s, later, d0}))
    case 1n+n SF{x, i, S.Mat{z, rest, e}, s, later, d0}:
      K.c2(rens(later, d0, dx.d(x), dx.mode(x)), st(n, ST{dx.ups(K.alen(later), x), K.lams.bn(K.alen(later), rest)}))
    case 1n+n SF{x, i, o, s, later, d0}:
      K.CX{}
    case 1n+n SM{x, K.LI{1n, tag, nl, pr}, S.Mat{k, h, S.Mat{j, i, e}}, s, later, d0}:
      K.c5(K.c5(K.t("if ("), s, K.t(" == "), tk.zero(dx.mode(x)), K.t(") { ")), st(n, SA{x, 1n, h, s, later, d0}), K.t("} else { "), st(n, SA{x, 2n, i, s, later, d0}), K.t("} "))
    case 1n+n SM{x, K.LI{0n, tag, 0n, False{}}, S.Mat{k1, h1, S.Mat{k2, h2, S.Efq{}}}, s, later, d0}:
      st(n, S2{x, K.gx.li(dx.g(x), k1), K.gx.li(dx.g(x), k2), h1, h2, s, later, d0})
    case 1n+n S2{x, K.LI{0n, t1, 0n, False{}}, K.LI{0n, t2, 0n, False{}}, h1, h2, s, later, d0}:
      K.c5(K.c5(K.t("if ("), tk.num(dx.mode(x), s), K.t(" == "), K.CN{t1}, K.t(") { ")), st(n, SA{x, 0n, h1, s, later, d0}), K.t("} else { "), st(n, SA{x, 0n, h2, s, later, d0}), K.t("} "))
    case 1n+n S2{x, l1, l2, h1, h2, s, later, d0}:
      K.CX{}
    case 1n+n SM{x, K.LI{0n, tag, 0n, False{}}, c, s, later, d0}:
      K.c3(K.c3(K.t("switch ("), tk.num(dx.mode(x), s), K.t(") { ")), st(n, SW{x, c, s, later, d0}), Bool.pick(K.Code, tagged(dx.mode(x)), K.t("default: return IMM(0); } "), K.t("default: BB_NEVER; } ")))
    case 1n+n SM{x, li, c, s, later, d0}:
      K.CX{}
    case 1n+n SW{x, S.Mat{k, h, m}, s, later, d0}:
      st(n, SV{x, K.gx.li(dx.g(x), k), h, m, s, later, d0})
    case 1n+n SW{x, S.Efq{}, s, later, d0}:
      K.CE{}
    case 1n+n SW{x, c, s, later, d0}:
      K.CX{}
    case 1n+n SV{x, K.LI{0n, tag, 0n, False{}}, h, m, s, later, d0}:
      K.c5(K.c3(K.t("case "), K.CN{tag}, K.t(": { ")), st(n, SA{x, 0n, h, s, later, d0}), K.t("} "), st(n, SW{x, m, s, later, d0}), K.CE{})
    case 1n+n SV{x, li, h, m, s, later, d0}:
      K.CX{}
    case 1n+n SA{x, kind, S.Prj{S.Lam{S.Q0{}, b}}, s, later, d0}:
      st(n, SA{dx.up(x), kind, b, s, later, d0})
    case 1n+n SA{x, 2n, S.Prj{S.Lam{q, b}}, s, later, d0}:
      K.c5(dw(dx.mode(x)), K.v(dx.d(x)), K.t(" = "), K.c2(tk.pred(dx.mode(x), s), K.t("; ")), st(n, SA{dx.up(x), 9n, b, s, later, d0}))
    case 1n+n SA{x, kind, S.Prj{S.Lam{q, b}}, s, later, d0}:
      K.CX{}
    case 1n+n SA{x, kind, S.Mat{z, rest, e}, s, later, d0}:
      K.c2(rens(later, d0, dx.d(x), dx.mode(x)), st(n, ST{dx.ups(K.alen(later), x), K.lams.bn(K.alen(later), rest)}))
    case 1n+n SA{x, kind, o, s, later, d0}:
      K.CX{}

# Functions
# ---------

def qual(mode: Nat) -> String:
  match mode:
    case 0n:
      "BB_DEV V d"
    case 1n:
      "static V x"
    case m:
      "static V f"

def def.ty(d: Maybe<&2, S.Def>) -> S.Tm:
  match d:
    case Some{S.Def{T, v}}:
      T
    case None{}:
      S.Rfl{}

# a def's type
def ty.at(b: GB, k: Nat) -> S.Tm:
  def.ty(List.get(&2, S.Def, gb.bk(b), k))

# the expansion's function is of words; the device's and the number
# lane's are of numbers, typed by the def's type
def fn.head(+b: GB, +mode: Nat, +k: Nat, +v: S.Tm, +ty: Bool) -> K.Code:
  K.c5(K.c4(K.t(Bool.pick(String, Nat.is_eq(mode, 0n), "BB_DEV ", "static ")), K.t(rty(ty.at(b, k), b)), K.t(" "), K.t(pfx(mode))), K.CN{k}, K.t("("), K.c2(tparams(ty.at(b, k), b, 0n, "", ty), K.void0(K.qs.live(K.lams.q(v)))), K.t(")"))

# how a def's body starts: in the expansion, with z_ (nothing, of its
# answer's type), which it answers at once where an argument met a task
# with no answer yet
def fn.open(+b: GB, mode: Nat, +k: Nat) -> K.Code:
  match mode:
    case 1n:
      K.c3(K.t(" { "), K.t(rty(ty.at(b, k), b)), K.t(" z_ = {0}; if (g_pend) return z_; for (;;) { "))
    case m:
      K.t(" { for (;;) { ")

# the levels of the live parameters
def plv(qs: List<&2, S.Q>, +l: Nat) -> List<&2, Nat>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{S.Q0{}, r}:
      plv(r, 1n+l)
    case Con{q, r}:
      Con{l, plv(r, 1n+l)}

def dx.of(b: GB, mode: Nat, +k: Nat, +v: S.Tm, forky: List<&2, Nat>, loopy: List<&2, Nat>) -> DX:
  match b:
    case GB{labs, ars, bl, bk, dn, u32k, natk, recs, ltys, f32k, arrk, sigk, lane}:
      DX{K.GX{labs, ars, bl, Nil{}, List.length(&2, S.Q, K.lams.q(v)), k, k}, mode, k, plv(K.lams.q(v), 0n), forky, loopy, Con{sigk, recs}, ltys}

def fn.pick(plain: Bool, i: String, +b: GB, +mode: Nat, +k: Nat, +v: S.Tm, forky: List<&2, Nat>, loopy: List<&2, Nat>) -> K.Code:
  match plain:
    case True{}:
      K.c4(fn.head(b, mode, k, v, True{}), fn.open(b, mode, k), st(fuel(), ST{dx.of(b, mode, k, v, forky, loopy), K.lams.b(v)}), K.t("} }\n"))
    case False{}:
      K.c4(fn.head(b, mode, k, v, True{}), K.t(" { return "), K.t(i), K.t("; }\n"))

def fn.go(+i: String, b: GB, mode: Nat, k: Nat, v: S.Tm, forky: List<&2, Nat>, loopy: List<&2, Nat>) -> K.Code:
  fn.pick(String.is_empty(i), i, b, mode, k, v, forky, loopy)

# Def k's function in a mode: Base's arithmetic by C's, else its body.
def fn(+b: GB, +mode: Nat, +k: Nat, forky: List<&2, Nat>, loopy: List<&2, Nat>) -> K.Code:
  fn.go(nintr(nm(gb.dn(b), k)), b, mode, k, K.body.at(gb.bk(b), k), forky, loopy)

# Which defs
# ----------

def bad(c: K.Code) -> Bool:
  match c:
    case K.CX{}:
      True{}
    case K.CC{a, b}:
      Bool.or(bad(a), bad(b))
    case K.CH{h}:
      bad(h)
    case o:
      False{}

# def k is fit for the device, the defs it calls aside
def lok(+b: GB, sc: List<&2, Nat>, +k: Nat) -> Bool:
  Bool.or(mac.ok(b, k), Bool.and(Bool.not(gen.only(gb.dn(b), k)), Bool.and(ty.ok(def.ty(List.get(&2, S.Def, gb.bk(b), k)), b, sc), Bool.not(bad(fn(b, 0n, k, Nil{}, Nil{}))))))

def keep.ok(ks: List<&2, Nat>, +b: GB, +sc: List<&2, Nat>) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      K.cons.if(lok(b, sc, k), k, keep.ok(r, b, sc))

def subset(ks: List<&2, Nat>, +big: List<&2, Nat>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, r}:
      Bool.and(K.has(big, k), subset(r, big))

def union(a: List<&2, Nat>, b: List<&2, Nat>) -> List<&2, Nat>:
  match a:
    case Nil{}:
      b
    case Con{k, r}:
      K.add1(union(r, b), k)

def devs.if(ok: Bool, rj: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match ok:
    case True{}:
      union(rj, acc)
    case False{}:
      acc

def devs.add(+rj: List<&2, Nat>, okl: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  devs.if(subset(rj, okl), rj, acc)

def devs.j(mac: Bool, j: Nat, +okl: List<&2, Nat>, +b: GB, acc: List<&2, Nat>) -> List<&2, Nat>:
  match mac:
    case True{}:
      acc
    case False{}:
      devs.add(dreach(fuel(), [j], Nil{}, gb.bk(b), gb.dn(b)), okl, acc)

# The defs the GPU lane takes: for each def called with a `!` that is
# fit with every def it may call (and is no macro itself), those defs.
def devs.go(js: List<&2, Nat>, +okl: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match js:
    case Nil{}:
      Nil{}
    case Con{+j, r}:
      devs.j(is.mac(gb.dn(b), j), j, okl, b, devs.go(r, okl, b))

# Loops and forks
# ---------------

def callees.if(intr: Bool, b: GB, k: Nat) -> List<&2, Nat>:
  match intr:
    case True{}:
      Nil{}
    case False{}:
      lrefs(K.body.at(gb.bk(b), k), Nil{})

def callees(+b: GB, +k: Nat) -> List<&2, Nat>:
  callees.if(is.intr(gb.dn(b), k), b, k)

# def k may call itself
def rec(+b: GB, +k: Nat) -> Bool:
  K.has(dreach(fuel(), callees(b, k), Nil{}, gb.bk(b), gb.dn(b)), k)

def any.rec(ks: List<&2, Nat>, +b: GB) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, r}:
      Bool.or(rec(b, k), any.rec(r, b))

# def k loops: it, or a def it may call, may call itself, so its text
# does not bound its work
def loops(+b: GB, k: Nat) -> Bool:
  any.rec(dreach(fuel(), [k], Nil{}, gb.bk(b), gb.dn(b)), b)

def loopy.of(ks: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      K.cons.if(loops(b, k), k, loopy.of(r, b))

# What a body does as statements: the defs it calls for a let's value or
# for its answer, and 999999n where it has a parallel let.
def stc(+f: Nat, t: S.Tm, acc: List<&2, Nat>) -> List<&2, Nat>:
  match f t:
    case 0n o:
      acc
    case 1n+n S.Ann{a, T}:
      stc(n, a, acc)
    case 1n+n S.Let{S.Q0{}, a, b}:
      stc(n, b, acc)
    case 1n+n S.Let{q, a, b}:
      stc(n, b, put(callee(a), acc))
    case 1n+n S.Lam{q, b}:
      stc(n, b, acc)
    case 1n+n S.Prj{h}:
      stc(n, h, acc)
    case 1n+n S.Mat{k, h, m}:
      stc(n, h, stc(n, m, acc))
    case 1n+n S.Ap{q, S.Prj{h}, S.Tup{r, c1, c2}}:
      Con{999999n, stc(n, h, acc)}
    case 1n+n S.Ap{q, a, x}:
      stc(n, S.head(a), acc)
    case 1n+n S.Ref{j}:
      Con{j, acc}
    case 1n+n o:
      acc

def meets(xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, r}:
      Bool.or(K.has(ys, x), meets(r, ys))

# one more round of: a def forks where its body, as statements, has a
# parallel let or calls a def that forks
def forky.step(ds: List<&2, Nat>, +fk: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      fk
    case Con{+j, r}:
      forky.step(r, K.cons.if(Bool.and(Bool.not(K.has(fk, j)), Bool.and(Bool.not(is.intr(gb.dn(b), j)), meets(stc(fuel(), K.body.at(gb.bk(b), j), Nil{}), Con{999999n, fk}))), j, fk), b)

def forky.it(n: Nat, +ds: List<&2, Nat>, fk: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match n:
    case 0n:
      fk
    case 1n+p:
      forky.it(p, ds, forky.step(ds, fk, b), b)

# The texts
# ---------

def maxar(ks: List<&2, Nat>, +ars: List<&2, Nat>) -> Nat:
  match ks:
    case Nil{}:
      1n
    case Con{k, r}:
      Nat.max(Maybe.default(&2, Nat, List.get(&2, Nat, ars, k), 0n), maxar(r, ars))

def fns(ks: List<&2, Nat>, +b: GB, +mode: Nat, +fk: List<&2, Nat>, +lp: List<&2, Nat>) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{k, r}:
      K.c2(fn(b, mode, k, fk, lp), fns(r, b, mode, fk, lp))

def heads(ks: List<&2, Nat>, +b: GB, +mode: Nat) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, r}:
      K.c3(fn.head(b, mode, k, K.body.at(gb.bk(b), k), False{}), K.t(";\n"), heads(r, b, mode))

# n of a task's arguments, from a[i] on, each between l and r
def aargs(n: Nat, +i: Nat, +l: String, +r: String) -> List<&2, K.Code>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{K.c3(K.t(l), K.CN{i}, K.t(r)), aargs(p, 1n+i, l, r)}

def ar.at(ars: List<&2, Nat>, k: Nat) -> Nat:
  Maybe.default(&2, Nat, List.get(&2, Nat, ars, k), 0n)

# `case k: return <p>k(a[0], ..);` for each def, each argument between l and r
def cases(ks: List<&2, Nat>, +ars: List<&2, Nat>, +p: String, +l: String, +r: String) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, s}:
      K.c5(K.c3(K.t("case "), K.CN{k}, K.t(": return ")), K.c3(K.t(p), K.CN{k}, K.t("(")), K.args.code(aargs(ar.at(ars, k), 0n, l, r)), K.t("); "), cases(s, ars, p, l, r))

# The number lane's def k under the general code's name: f<k>, of words,
# calls n<k>, of numbers; and t<k>, the task a fork makes of a call of
# n<k>: a closure of its arguments, each a number in a word.
def wrap.go(+b: GB, +k: Nat, +v: S.Tm, +T: S.Tm) -> K.Code:
  K.c5(K.c5(K.t("static V f"), K.CN{k}, K.t("("), K.c2(K.params(K.lams.q(v), 0n, "", True{}), K.void0(K.qs.live(K.lams.q(v)))), K.t(") { return ")),
    K.c5(K.t(rout.at(b, rk(T, b))), K.t("(n"), K.CN{k}, K.t("("), wargs(T, b, 0n, "")), K.t(")); }\n"),
    K.c5(K.c5(K.t("typedef struct F"), K.CN{k}, K.t(" { Task t; "), fparams(T, b, 0n), K.c2(K.t(rty(T, b)), K.t(" res; } F"))), K.c2(K.CN{k}, K.t(";\nstatic void r")), K.c2(K.CN{k}, K.t("(Task* t) { F")), K.c4(K.CN{k}, K.t("* f = (F"), K.CN{k}, K.t("*)t; f->res = n")), K.c4(K.CN{k}, K.t("("), K.args.code(aargs(K.qs.live(K.lams.q(v)), 0n, "f->a", "")), K.t("); }\n"))), K.CE{})

def wraps(ks: List<&2, Nat>, +b: GB) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, r}:
      K.c2(wrap.go(b, k, K.body.at(gb.bk(b), k), ty.at(b, k)), wraps(r, b))

def minus(js: List<&2, Nat>, +ds: List<&2, Nat>) -> List<&2, Nat>:
  match js:
    case Nil{}:
      Nil{}
    case Con{+j, r}:
      K.cons.if(Bool.not(K.has(ds, j)), j, minus(r, ds))

# the pairs the types of the defs ks name
def pairs.of(ks: List<&2, Nat>, +b: GB, acc: List<&2, Nat>) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      acc
    case Con{k, r}:
      pairs.of(r, b, sig.pairs(ty.at(b, k), b, acc))

# the pairs the array operations answer with: (array, cell), (array, size), (array, array)
def pairs.arr(+f: Nat, +u: Nat) -> List<&2, Nat>:
  [pair.k(990001n, 990001n), pair.k(990002n, 990002n), pair.k(990001n, u), pair.k(990002n, u), pair.k(990001n, f)]

def mparams(qs: List<&2, S.Q>, +l: Nat, +sep: String) -> K.Code:
  match qs:
    case Nil{}:
      K.CE{}
    case Con{S.Q0{}, r}:
      mparams(r, 1n+l, sep)
    case Con{q, r}:
      K.c3(K.t(sep), K.v(l), mparams(r, 1n+l, ", "))

# a macro def's C in a mode: #define <d, x or n><k>(its live parameters) its text
def mdef(+mode: Nat, +k: Nat, +b: GB) -> K.Code:
  K.c5(K.c4(K.t("#define "), K.t(pfx(mode)), K.CN{k}, K.t("(")), mparams(K.lams.q(K.body.at(gb.bk(b), k)), 0n, ""), K.t(") "), K.t(mac.text(mode, nm(gb.dn(b), k))), K.t("\n"))

def mdefs(ks: List<&2, Nat>, +mode: Nat, +b: GB) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, r}:
      K.c2(Bool.pick(K.Code, String.is_empty(mac.text(mode, nm(gb.dn(b), k))), K.CE{}, mdef(mode, k, b)), mdefs(r, mode, b))

# the array operations for the two kinds of cells: on the host
# (rt/runtime.c: A_HELPERS; X_HELPERS, the expansion's, where the program
# has the GPU lane), and on the device (rt/gpu_head.cu: A_DEV)
def ahelp(+f: Nat, +u: Nat) -> K.Code:
  K.t("A_HELPERS(AF, float, " ++ pname(pair.k(990001n, f)) ++ ", " ++ pname(pair.k(990001n, u)) ++ ", " ++ pname(pair.k(990001n, 990001n)) ++ ", FV)\n"
    ++ "A_HELPERS(AU, uint32_t, " ++ pname(pair.k(990002n, u)) ++ ", " ++ pname(pair.k(990002n, u)) ++ ", " ++ pname(pair.k(990002n, 990002n)) ++ ", IMMU)\n"
    ++ "#ifdef BB_GPU\nX_HELPERS(AF, " ++ pname(pair.k(990001n, 990001n)) ++ ")\nX_HELPERS(AU, " ++ pname(pair.k(990002n, 990002n)) ++ ")\n#endif\n")

def ahelp.dev(+f: Nat, +u: Nat) -> K.Code:
  K.t("A_DEV(AF, float, " ++ pname(pair.k(990001n, f)) ++ ", " ++ pname(pair.k(990001n, u)) ++ ", " ++ pname(pair.k(990001n, 990001n)) ++ ")\n"
    ++ "A_DEV(AU, uint32_t, " ++ pname(pair.k(990002n, u)) ++ ", " ++ pname(pair.k(990002n, u)) ++ ", " ++ pname(pair.k(990002n, 990002n)) ++ ")\n")

# The GPU lane
# ------------

# the defs of ks that are no macro: each has functions of its own
def nomac(ks: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      K.cons.if(Bool.not(is.mac(gb.dn(b), k)), k, nomac(r, b))

# the macros of ks that read or write a cell: the expansion has none of them
def cellm(ks: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      K.cons.if(Bool.and(is.mac(gb.dn(b), k), Bool.not(is.xmac(gb.dn(b), k))), k, cellm(r, b))

# def k may run in the expansion as it is: it does not loop, and no def
# it may call reads or writes a cell
def xpure(+b: GB, +cm: List<&2, Nat>, +k: Nat) -> Bool:
  Bool.and(Bool.not(loops(b, k)), Bool.not(meets(dreach(fuel(), [k], Nil{}, gb.bk(b), gb.dn(b)), cm)))

# The defs the expansion has a function for (x<k>): those that fork,
# and those that may run there as they are. Every other def is a task
# where the expansion calls it.
def xs.of(ks: List<&2, Nat>, +fk: List<&2, Nat>, +cm: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      K.cons.if(Bool.or(K.has(fk, k), xpure(b, cm, k)), k, xs.of(r, fk, cm, b))

# a def that forks names a macro that reads or writes a cell: the
# expansion cannot be written (the lane then takes no def)
def xbad(fk: List<&2, Nat>, +cm: List<&2, Nat>, +b: GB) -> Bool:
  match fk:
    case Nil{}:
      False{}
    case Con{k, r}:
      Bool.or(meets(lrefs(K.body.at(gb.bk(b), k), Nil{}), cm), xbad(r, cm, b))

# the most words a task's arguments are, and its answer
def maxwa(ks: List<&2, Nat>, +b: GB) -> Nat:
  match ks:
    case Nil{}:
      1n
    case Con{k, r}:
      Nat.max(w.args(ty.at(b, k), b), maxwa(r, b))

def maxwr(ks: List<&2, Nat>, +b: GB) -> Nat:
  match ks:
    case Nil{}:
      1n
    case Con{k, r}:
      Nat.max(w.res(ty.at(b, k), b), maxwr(r, b))

# for each live parameter: w = wput(w, v<level>);
def wputs(T: S.Tm, +l: Nat) -> K.Code:
  match T:
    case S.All{S.Q0{}, a, c}:
      wputs(c, 1n+l)
    case S.All{q, a, c}:
      K.c4(K.t("w = wput(w, "), K.v(l), K.t("); "), wputs(c, 1n+l))
    case o:
      K.CE{}

# for each live parameter: <its type> v<level>; a = wget(a, &v<level>, bk);
def wgets(T: S.Tm, +b: GB, +l: Nat) -> K.Code:
  match T:
    case S.All{S.Q0{}, a, c}:
      wgets(c, b, 1n+l)
    case S.All{q, a, c}:
      K.c5(K.c3(K.t(cty(b, tk(a, b))), K.t(" "), K.v(l)), K.t("; a = wget(a, &"), K.v(l), K.t(", bk); "), wgets(c, b, 1n+l))
    case o:
      K.CE{}

# the live parameters' names: v<level>, ..
def vnames(T: S.Tm, +l: Nat, +sep: String) -> K.Code:
  match T:
    case S.All{S.Q0{}, a, c}:
      vnames(c, 1n+l, sep)
    case S.All{q, a, c}:
      K.c3(K.t(sep), K.v(l), vnames(c, 1n+l, ", "))
    case o:
      K.CE{}

# for the i-th live parameter: w = wput(w, xtok(<the general code's word a[i] as its number>));
def ins(T: S.Tm, +b: GB, +i: Nat) -> K.Code:
  match T:
    case S.All{S.Q0{}, a, c}:
      ins(c, b, i)
    case S.All{q, a, c}:
      K.c5(K.t("w = wput(w, xtok("), K.t(cin(b, tk(a, b))), K.t("(a["), K.c2(K.CN{i}, K.t("]))); ")), ins(c, b, 1n+i))
    case o:
      K.CE{}

# tk<k>: a call of def k as a task, in the expansion. Its arguments'
# words are the task; it answers the task's answer, or sets g_pend where
# it has none yet (then the task is one of this round's).
def tkdef(+b: GB, +k: Nat, +T: S.Tm) -> K.Code:
  K.c5(K.c5(K.t("static "), K.t(rty(T, b)), K.t(" tk"), K.CN{k}, K.t("(")), K.c2(tparams(T, b, 0n, "", True{}), K.void0(K.qs.live(K.lams.q(K.body.at(gb.bk(b), k))))),
    K.c3(K.t(") { "), K.t(rty(T, b)), K.c3(K.t(" z_ = {0}; if (g_pend) return z_; V a["), K.CN{Nat.max(1n, w.args(T, b))}, K.t("] = {0}; V* w = a; "))), wputs(T, 0n),
    K.c5(K.c3(K.t("const V* r = bb_task("), K.CN{k}, K.t(", a, ")), K.CN{w.args(T, b)}, K.t(", "), K.CN{w.res(T, b)}, K.t("); if (!r) { g_pend = 1; return z_; } wget(r, &z_, 0); return z_; }\n")))

def tkdefs(ks: List<&2, Nat>, +b: GB) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, r}:
      K.c2(tkdef(b, k, ty.at(b, k)), tkdefs(r, b))

# `case k: { <the task's words a as def k's arguments> wput(r, <p>k(..)); return; }`
# for each def: on the device p is d; where a `!` starts, x for a def
# the expansion has a function for (xs), tk for another
def wcase(+b: GB, +k: Nat, +T: S.Tm, +p: String) -> K.Code:
  K.c5(K.c3(K.t("case "), K.CN{k}, K.t(": { ")), wgets(T, b, 0n), K.c3(K.t("wput(r, "), K.t(p), K.CN{k}), K.c3(K.t("("), vnames(T, 0n, ""), K.t(")); return; } ")), K.CE{})

def dcases(ks: List<&2, Nat>, +b: GB) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, s}:
      K.c2(wcase(b, k, ty.at(b, k), "d"), dcases(s, b))

def xcases(ks: List<&2, Nat>, +xs: List<&2, Nat>, +b: GB) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, s}:
      K.c2(wcase(b, k, ty.at(b, k), Bool.pick(String, K.has(xs, k), "x", "tk")), xcases(s, xs, b))

# `case k: { <the general code's words a, as numbers, tokens for arrays, to the words w> return; }`
def icases(ks: List<&2, Nat>, +b: GB) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, s}:
      K.c5(K.t("case "), K.CN{k}, K.t(": { "), K.c2(ins(ty.at(b, k), b, 0n), K.t("return; } ")), icases(s, b))

# `case k: { <the answer's words a as the general code's word> }`
def ocase(+b: GB, +k: Nat, +T: S.Tm) -> K.Code:
  K.c5(K.c3(K.t("case "), K.CN{k}, K.t(": { ")), K.t(rty(T, b)), K.t(" z_; wget(a, &z_, bk); return "), K.t(rout.at(b, rk(T, b))), K.t("(xuntok(z_)); } "))

def ocases(ks: List<&2, Nat>, +b: GB) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, s}:
      K.c2(ocase(b, k, ty.at(b, k)), ocases(s, b))

# What the GPU lane adds to a program. devs: the defs it has code for.
# pre: what the host's C starts with. extra: the expansions and the
# tables, after the host's defs and the number lane's. gpu: the device's
# file (OUT.gpu.cu), "" where there is no such def. cpu: the defs called
# with a `!` that it does not take; unfit: the defs those may call that
# are not fit for the device (or, where all are, the defs that fork and
# read or write a cell themselves: the expansion has no cell).
type Plan is Data:
  Plan{+devs: List<&2, Nat>, +pre: String, +extra: String, +gpu: String, +cpu: List<&2, Nat>, +unfit: List<&2, Nat>}

# ds: the defs the lane takes, macros too; nm: those that are no macro;
# fk: those that fork; xs: those the expansion has a function for; ts:
# those that are tasks there
def plan.f(+b: GB, +ds: List<&2, Nat>, +nm: List<&2, Nat>, +fk: List<&2, Nat>, +xs: List<&2, Nat>, +ts: List<&2, Nat>, +ma: String, +mr: String, cpu: List<&2, Nat>, unfit: List<&2, Nat>, head: String, tail: String) -> Plan:
  Plan{nm, "#define BB_GPU 1\n#define BB_MAXA " ++ ma ++ "\n#define BB_MAXR " ++ mr ++ "\n",
    K.flat(K.c5(K.c2(mdefs(ds, 1n, b), tkdefs(nm, b)), heads(xs, b, 1n), fns(xs, b, 1n, fk, ts),
      K.c5(K.c3(K.t("static void bb_in(uint32_t fid, V* a, V* w) { switch (fid) { "), icases(nm, b), K.t("default: return; } }\n")),
        K.c3(K.t("static void bb_x(uint32_t fid, const V* a, V* r) { void* const* bk = 0; switch (fid) { "), xcases(nm, xs, b), K.t("default: return; } }\n")),
        K.c3(K.t("static V bb_out(uint32_t fid, const V* a) { void* const* bk = 0; switch (fid) { "), ocases(nm, b), K.t("default: return IMM(0); } }\n")),
        K.CE{}, K.CE{}),
      K.c3(K.t("static V bb_f(uint32_t fid, V* a) { switch (fid) { "), cases(nm, gb.ars(b), "f", "a[", "]"), K.t("default: return IMM(0); } }\n"))), ""),
    head ++ "#define BB_MAXA " ++ ma ++ "\n#define BB_MAXR " ++ mr ++ "\n" ++ K.flat(K.c5(
      K.c3(rdefs(gb.recs(b), True{}, b), pdefs(pairs.of(nm, b, pairs.arr(gb.f32k(b), gb.u32k(b))), True{}, b), ahelp.dev(gb.f32k(b), gb.u32k(b))),
      mdefs(ds, 0n, b), heads(nm, b, 0n), fns(nm, b, 0n, Nil{}, Nil{}),
      K.c3(K.t("BB_DEV void bb_dispatch(uint32_t fid, const V* a, V* r, void* const* bk) { switch (fid) { "), dcases(nm, b), K.t("default: return; } }\n"))), tail),
    cpu, unfit}

def plan.x(+b: GB, +ds: List<&2, Nat>, +nm: List<&2, Nat>, +fk: List<&2, Nat>, +xs: List<&2, Nat>, cpu: List<&2, Nat>, unfit: List<&2, Nat>, head: String, tail: String) -> Plan:
  plan.f(b, ds, nm, fk, xs, minus(nm, xs), Nat.show(Nat.max(maxar(nm, gb.ars(b)), maxwa(nm, b))), Nat.show(maxwr(nm, b)), cpu, unfit, head, tail)

# the defs that fork and name a macro that reads or writes a cell
def xbads(fk: List<&2, Nat>, +cm: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match fk:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      K.cons.if(meets(lrefs(K.body.at(gb.bk(b), k), Nil{}), cm), k, xbads(r, cm, b))

def plan.c(none: Bool, +b: GB, +ds: List<&2, Nat>, +nm: List<&2, Nat>, +fk: List<&2, Nat>, +cm: List<&2, Nat>, +js: List<&2, Nat>, unfit: List<&2, Nat>, head: String, tail: String) -> Plan:
  match none:
    case True{}:
      Plan{Nil{}, "", "", "", js, union(xbads(fk, cm, b), unfit)}
    case False{}:
      plan.x(b, ds, nm, fk, xs.of(nm, fk, cm, b), minus(js, ds), unfit, head, tail)

def plan.e(+b: GB, +ds: List<&2, Nat>, +nm: List<&2, Nat>, +fk: List<&2, Nat>, +cm: List<&2, Nat>, +js: List<&2, Nat>, unfit: List<&2, Nat>, head: String, tail: String) -> Plan:
  plan.c(Bool.or(List.is_empty(&2, Nat, nm), xbad(fk, cm, b)), b, ds, nm, fk, cm, js, unfit, head, tail)

def plan.d(+b: GB, +ds: List<&2, Nat>, +js: List<&2, Nat>, unfit: List<&2, Nat>, head: String, tail: String) -> Plan:
  plan.e(b, ds, nomac(ds, b), forky.it(List.length(&2, Nat, ds), ds, Nil{}, b), cellm(ds, b), js, unfit, head, tail)

def plan.a(+b: GB, +js: List<&2, Nat>, +rs: List<&2, Nat>, +okl: List<&2, Nat>, head: String, tail: String) -> Plan:
  plan.d(b, devs.go(js, okl, b), js, minus(rs, okl), head, tail)

def plan.o(+b: GB, +sc: List<&2, Nat>, +js: List<&2, Nat>, +rs: List<&2, Nat>, head: String, tail: String) -> Plan:
  plan.a(b, js, rs, keep.ok(rs, b, sc), head, tail)

def plan.b(+b: GB, +sc: List<&2, Nat>, +js: List<&2, Nat>, head: String, tail: String) -> Plan:
  plan.o(b, sc, js, dreach(fuel(), js, Nil{}, gb.bk(b), gb.dn(b)), head, tail)

def plan.r(+bk: S.Book, dn: List<&2, String>, +g: E.Glo, k: Nat, head: String, tail: String, sc: List<&2, Nat>, +recs: List<&2, Nat>) -> Plan:
  plan.b(GB{K.labs.of(g), K.ars.of(bk), K.bl.of(g), bk, dn, tyk(E.glo.types(g), K.bl.of(g), 0n), tyk(E.glo.types(g), K.bl.of(g), 8n), recs, ltys.of(E.glo.types(g)),
    tyk(E.glo.types(g), K.bl.of(g), 13n), glo.k(g, "Array"), E.bl.get(K.bl.of(g), 10n), 0n}, union(recs, sc), bangs.all(bk, 0n, K.reach(10000000n, [k], Nil{}, bk), Nil{}), head, tail)

def plan.t(+bk: S.Book, dn: List<&2, String>, +g: E.Glo, k: Nat, head: String, tail: String, +sc: List<&2, Nat>) -> Plan:
  plan.r(bk, dn, g, k, head, tail, sc, recs.of(E.glo.types(g), bk, sc))

# The GPU lane's part of the program whose main is def k. head and tail:
# the runtime's text for the device's file (rt/gpu_head.cu, gpu_tail.cu).
def plan(+bk: S.Book, dn: List<&2, String>, +g: E.Glo, k: Nat, head: String, tail: String) -> Plan:
  plan.t(bk, dn, g, k, head, tail, Con{tyk(E.glo.types(g), K.bl.of(g), 13n), K.scal(E.glo.types(g), K.bl.of(g))})

# The number lane on the CPU
# --------------------------

# The defs the host's C has as statements of numbers (mode 2), and their
# text. A def is one when it is fit (its type and body are of numbers
# only), every def it may call is fit, and neither it nor one of those
# has a `!` call (that one stays with the compiler's general code, which
# hands it to the runtime). Their functions have the general ones' names and types, f<k>
# of words, so every caller calls them as it did.
type NPlan is Data:
  NPlan{+nums: List<&2, Nat>, +text: String}

def nobang(+b: GB, k: Nat) -> Bool:
  List.is_empty(&2, Nat, bangs(K.body.at(gb.bk(b), k), Nil{}))

def nobangs(ks: List<&2, Nat>, +b: GB) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, r}:
      Bool.and(nobang(b, k), nobangs(r, b))

# def k with the defs rs it may call: all fit, none with a `!` call
def num.ok(+rs: List<&2, Nat>, +okl: List<&2, Nat>, +b: GB) -> Bool:
  Bool.and(subset(rs, okl), nobangs(rs, b))

# (a def that is a macro here keeps the general code's function)
def nums.of(ks: List<&2, Nat>, +okl: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      K.cons.if(Bool.and(Bool.not(is.mac(gb.dn(b), k)), num.ok(dreach(fuel(), [k], Nil{}, gb.bk(b), gb.dn(b)), okl, b)), k, nums.of(r, okl, b))

# The lane's text: the records, the pairs (of every fit def's type: the
# GPU lane's expansion has them too), the array operations, the macros,
# then the defs (their heads, the general code's names for them, their
# bodies).
def nplan.c(+b: GB, +ns: List<&2, Nat>, +okl: List<&2, Nat>) -> NPlan:
  NPlan{ns, K.flat(K.c5(rdefs(gb.recs(b), False{}, b), K.c3(pdefs(pairs.of(okl, b, pairs.arr(gb.f32k(b), gb.u32k(b))), False{}, b), ahelp(gb.f32k(b), gb.u32k(b)), mdefs(okl, 2n, b)), heads(ns, b, 2n), wraps(ns, b), fns(ns, b, 2n, Nil{}, Nil{})), "")}

def nplan.b(+b: GB, +okl: List<&2, Nat>) -> NPlan:
  nplan.c(b, nums.of(okl, okl, b), okl)

def nplan.a(+b: GB, sc: List<&2, Nat>, rs: List<&2, Nat>) -> NPlan:
  nplan.b(b, keep.ok(rs, b, sc))

def nplan.r(+bk: S.Book, dn: List<&2, String>, +g: E.Glo, k: Nat, sc: List<&2, Nat>, +recs: List<&2, Nat>) -> NPlan:
  nplan.a(GB{K.labs.of(g), K.ars.of(bk), K.bl.of(g), bk, dn, tyk(E.glo.types(g), K.bl.of(g), 0n), tyk(E.glo.types(g), K.bl.of(g), 8n), recs, ltys.of(E.glo.types(g)),
    tyk(E.glo.types(g), K.bl.of(g), 13n), glo.k(g, "Array"), E.bl.get(K.bl.of(g), 10n), 2n}, union(recs, sc), K.reach(10000000n, [k], Nil{}, bk))

def nplan.t(+bk: S.Book, dn: List<&2, String>, +g: E.Glo, k: Nat, +sc: List<&2, Nat>) -> NPlan:
  nplan.r(bk, dn, g, k, sc, recs.of(E.glo.types(g), bk, sc))

# (F32 is a number of the CPU's number lane: a float)
def nplan(+bk: S.Book, dn: List<&2, String>, +g: E.Glo, k: Nat) -> NPlan:
  nplan.t(bk, dn, g, k, Con{tyk(E.glo.types(g), K.bl.of(g), 13n), K.scal(E.glo.types(g), K.bl.of(g))})

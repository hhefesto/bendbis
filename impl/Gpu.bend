import Base
import ../Spec.bend as S
import ./Elab.bend as E
import ./Compile.bend as K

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

def cons.if(c: Bool, k: Nat, r: List<&2, Nat>) -> List<&2, Nat>:
  match c:
    case True{}:
      Con{k, r}
    case False{}:
      r

def all.dead(cs: List<&2, E.CI>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{E.CI{n, lab, fs}, r}:
      Bool.and(Nat.is_eq(K.live.n(fs), 0n), all.dead(r))

def hd.lab(cs: List<&2, E.CI>) -> Nat:
  match cs:
    case Nil{}:
      0n
    case Con{E.CI{n, lab, fs}, r}:
      lab

# the datatypes (their defs' places) that are U32, Nat, or have no live
# field in any constructor
def scal(ts: List<&2, E.TI>, +bl: E.BL) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{E.TI{k, +cs}, r}:
      cons.if(Bool.or(all.dead(cs), Bool.or(Nat.is_eq(hd.lab(cs), E.bl.get(bl, 8n)), Nat.is_eq(hd.lab(cs), E.bl.get(bl, 0n)))), k, scal(r, bl))

# a def's type takes and answers such values only
def ty.ok(T: S.Tm, +sc: List<&2, Nat>) -> Bool:
  match T:
    case S.All{S.Q0{}, a, b}:
      ty.ok(b, sc)
    case S.All{q, S.Ref{k}, b}:
      Bool.and(K.has(sc, k), ty.ok(b, sc))
    case S.All{q, a, b}:
      False{}
    case S.Ref{k}:
      K.has(sc, k)
    case o:
      False{}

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
  GB{+labs: List<&2, K.LI>, +ars: List<&2, Nat>, +bl: E.BL, +bk: S.Book, +dn: List<&2, String>}

def gb.bk(b: GB) -> S.Book:
  match b:
    case GB{labs, ars, bl, bk, dn}:
      bk

def gb.dn(b: GB) -> List<&2, String>:
  match b:
    case GB{labs, ars, bl, bk, dn}:
      dn

def gb.ars(b: GB) -> List<&2, Nat>:
  match b:
    case GB{labs, ars, bl, bk, dn}:
      ars

# Where a def's code is being written. mode: 0 for the device, 1 the
# expansion. self: the def. pl: the levels of its live parameters.
# forky: the defs that fork; loopy: those that loop.
type DX is Data:
  DX{+g: K.GX, +mode: Nat, +self: Nat, +pl: List<&2, Nat>, +forky: List<&2, Nat>, +loopy: List<&2, Nat>}

def dx.g(x: DX) -> K.GX:
  match x:
    case DX{g, mode, self, pl, forky, loopy}:
      g

def dx.d(x: DX) -> Nat:
  K.gx.d(dx.g(x))

def dx.mode(x: DX) -> Nat:
  match x:
    case DX{g, mode, self, pl, forky, loopy}:
      mode

def dx.self(x: DX) -> Nat:
  match x:
    case DX{g, mode, self, pl, forky, loopy}:
      self

def dx.pl(x: DX) -> List<&2, Nat>:
  match x:
    case DX{g, mode, self, pl, forky, loopy}:
      pl

def dx.forky(x: DX) -> List<&2, Nat>:
  match x:
    case DX{g, mode, self, pl, forky, loopy}:
      forky

def dx.loopy(x: DX) -> List<&2, Nat>:
  match x:
    case DX{g, mode, self, pl, forky, loopy}:
      loopy

def dx.up(x: DX) -> DX:
  match x:
    case DX{g, mode, self, pl, forky, loopy}:
      DX{K.gx.up(g), mode, self, pl, forky, loopy}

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

# a def's function: d<k> on the device, f<k> (the CPU's) in the expansion
def pfx(mode: Nat) -> String:
  match mode:
    case 0n:
      "d"
    case m:
      "f"

def call.if(ok: Bool, mode: Nat, j: Nat, cs: List<&2, K.Code>) -> K.Code:
  match ok:
    case True{}:
      K.c5(K.t(pfx(mode)), K.CN{j}, K.t("("), K.args.code(cs), K.t(")"))
    case False{}:
      K.CX{}

# a call of def j on cs, which must be all its live arguments
def call.code(+x: DX, +j: Nat, +cs: List<&2, K.Code>) -> K.Code:
  call.if(Nat.is_eq(List.length(&2, K.Code, cs), K.gx.ar(dx.g(x), j)), dx.mode(x), j, cs)

# a U32 written out: n is its number + 1
def u32.code(n: Nat) -> K.Code:
  match n:
    case 0n:
      K.CX{}
    case 1n+m:
      K.c3(K.t("IMM("), K.CN{m}, K.t("u)"))

type XO is Data:
  XE{+x: DX, +t: S.Tm}
  XP{+x: DX, +h: S.Tm, +xs: List<&2, S.Arg>}
  XR{+x: DX, +j: Nat, +cs: K.Code}
  XA{+x: DX, +xs: List<&2, S.Arg>}
  XC{+x: DX, +li: K.LI, +p: S.Tm}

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
      ex(n, XC{x, K.gx.li(dx.g(x), k), p})
    case 1n+n XC{x, K.LI{1n, tag, nl, pr}, p}:
      K.t("IMM(0)")
    case 1n+n XC{x, K.LI{2n, tag, nl, pr}, S.Tup{q, a, e}}:
      K.c3(K.t("SUCC("), ex(n, XE{x, a}), K.t(")"))
    case 1n+n XC{x, K.LI{3n, tag, nl, pr}, S.Tup{q, w, e}}:
      u32.code(K.word.lit(w, K.gx.bl(dx.g(x), 3n), K.gx.bl(dx.g(x), 4n)))
    case 1n+n XC{x, K.LI{4n, tag, nl, pr}, p}:
      ex(n, XE{x, K.hd.tm(K.pay.live(p))})
    case 1n+n XC{x, K.LI{0n, tag, 0n, False{}}, p}:
      K.c3(K.t("IMM("), K.CN{tag}, K.t(")"))
    case 1n+n XC{x, li, p}:
      K.CX{}
    case 1n+n XE{x, S.Lab{k}}:
      K.c3(K.t("IMM("), K.CN{k}, K.t(")"))
    case 1n+n XE{x, o}:
      K.CX{}

# Calls that may fork
# -------------------

def task(+j: Nat, +cs: List<&2, K.Code>) -> K.Code:
  K.c5(K.c5(K.t("bb_task("), K.CN{j}, K.t(", "), K.CN{List.length(&2, K.Code, cs)}, K.t(", ")), K.task.args(cs), K.t(")"), K.CE{}, K.CE{})

def xcall(j: Nat, cs: List<&2, K.Code>) -> K.Code:
  K.c5(K.t("x"), K.CN{j}, K.t("("), K.args.code(cs), K.t(")"))

# How the expansion takes a call of def j on n arguments: 2 it goes on
# into it (j forks), 1 it is a task (j loops), 0 it runs it here.
def xkind(+x: DX, +j: Nat, n: Nat) -> Nat:
  Bool.pick(Nat, Bool.not(Nat.is_eq(n, K.gx.ar(dx.g(x), j))), 0n, Bool.pick(Nat, K.has(dx.forky(x), j), 2n, Bool.pick(Nat, K.has(dx.loopy(x), j), 1n, 0n)))

# pos 0: a parallel let's call, a task once g_lanes are side by side
def xc.j(kind: Nat, pos: Nat, x: DX, +j: Nat, +cs: List<&2, K.Code>, t: S.Tm) -> K.Code:
  match kind pos:
    case 0n p:
      ex(fuel(), XE{x, t})
    case 1n p:
      task(j, cs)
    case k 0n:
      K.c5(K.t("(g_width >= g_lanes ? "), task(j, cs), K.t(" : "), xcall(j, cs), K.t(")"))
    case k p:
      xcall(j, cs)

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
    case 0n:
      ex(fuel(), XE{x, t})
    case m:
      xc1(100n, x, t, pos)

# The code of a term where a call may be handed over: a parallel let's
# call (pos 0), a let's value or an answer (pos 1). On the device it is
# the expression.
def xc(+x: DX, t: S.Tm, pos: Nat) -> K.Code:
  xc.m(dx.mode(x), x, t, pos)

# Answers
# -------

def tmps(cs: List<&2, K.Code>, +i: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CE{}
    case Con{c, r}:
      K.c5(K.t("V n"), K.CN{i}, K.t(" = "), K.c2(c, K.t("; ")), tmps(r, 1n+i))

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
      K.c4(K.t("{ "), tmps(cs, 0n), asg(dx.pl(x), 0n), K.t("continue; } "))
    case False{}:
      K.c3(K.t("return "), xc(x, t, 1n), K.t("; "))

def tail.at(+x: DX, +j: Nat, +cs: List<&2, K.Code>, t: S.Tm) -> K.Code:
  tail.go(Bool.and(Nat.is_eq(j, dx.self(x)), Nat.is_eq(List.length(&2, K.Code, cs), K.gx.ar(dx.g(x), j))), x, cs, t)

def tail(+x: DX, j: Nat, xs: List<&2, S.Arg>, t: S.Tm) -> K.Code:
  tail.at(x, j, K.unl(ex(fuel(), XA{x, xs})), t)

# Parallel lets
# -------------

def comps.code(cs: List<&2, S.Tm>, +x: DX, +l: Nat) -> K.Code:
  match cs:
    case Nil{}:
      K.CE{}
    case Con{c, r}:
      K.c5(K.t("V "), K.v(l), K.t(" = "), K.c2(xc(x, c, 0n), K.t("; ")), comps.code(r, x, 1n+l))

def pend.or(m: Nat, +l: Nat) -> K.Code:
  match m:
    case 0n:
      K.t("0")
    case 1n+p:
      K.c3(K.v(l), K.t(" == BB_PEND || "), pend.or(p, 1n+l))

def par.open(mode: Nat, m: Nat) -> K.Code:
  match mode:
    case 0n:
      K.CE{}
    case k:
      K.c3(K.t("g_width *= "), K.CN{m}, K.t("; "))

def par.close(mode: Nat, +m: Nat, l: Nat) -> K.Code:
  match mode:
    case 0n:
      K.CE{}
    case k:
      K.c5(K.t("g_width /= "), K.CN{m}, K.t("; if ("), pend.or(m, l), K.t(") return BB_PEND; "))

def pend1(mode: Nat, l: Nat) -> K.Code:
  match mode:
    case 0n:
      K.CE{}
    case k:
      K.c3(K.t("if ("), K.v(l), K.t(" == BB_PEND) return BB_PEND; "))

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
      K.c5(K.c3(K.t("V "), K.v(dx.d(x)), K.t(" = ")), xc(x, a, 1n), K.t("; "), pend1(dx.mode(x), dx.d(x)), st(n, ST{dx.up(x), b}))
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
      K.c4(par.open(dx.mode(x), m), comps.code(cs, x, dx.d(x)), par.close(dx.mode(x), m, dx.d(x)), st(n, ST{dx.ups(m, x), b}))
    case 1n+n SQ{False{}, x, h, xs}:
      K.CX{}
    case 1n+n SQ{True{}, x, h, xs}:
      K.c2(K.rens(List.take(&2, S.Arg, xs, K.pre.n(h)), dx.d(x), dx.d(x)),
        st(n, SM{dx.ups(K.pre.n(h), x), K.gx.li(dx.g(x), K.first.lab(K.lams.b(h))), K.chain.of(K.lams.b(h)),
          K.v(K.arg.lvl(Maybe.default(&2, S.Arg, List.get(&2, S.Arg, xs, K.pre.n(h)), S.Arg{S.Q1{}, S.Rfl{}}), dx.d(x))),
          List.drop(&2, S.Arg, xs, Nat.add(1n, K.pre.n(h))), dx.d(x)}))
    case 1n+n SM{x, K.LI{1n, tag, nl, pr}, S.Mat{k, h, S.Mat{j, i, e}}, s, later, d0}:
      K.c5(K.c3(K.t("if ("), s, K.t(" == IMM(0)) { ")), st(n, SA{x, 1n, h, s, later, d0}), K.t("} else { "), st(n, SA{x, 2n, i, s, later, d0}), K.t("} "))
    case 1n+n SM{x, K.LI{0n, tag, 0n, False{}}, c, s, later, d0}:
      K.c3(K.c3(K.t("switch (NUM("), s, K.t(")) { ")), st(n, SW{x, c, s, later, d0}), K.t("default: return IMM(0); } "))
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
      K.c5(K.t("V "), K.v(dx.d(x)), K.t(" = PRED("), K.c2(s, K.t("); ")), st(n, SA{dx.up(x), 9n, b, s, later, d0}))
    case 1n+n SA{x, kind, S.Prj{S.Lam{q, b}}, s, later, d0}:
      K.CX{}
    case 1n+n SA{x, kind, S.Mat{z, rest, e}, s, later, d0}:
      K.c2(K.rens(later, d0, dx.d(x)), st(n, ST{dx.ups(K.alen(later), x), K.lams.bn(K.alen(later), rest)}))
    case 1n+n SA{x, kind, o, s, later, d0}:
      K.CX{}

# Functions
# ---------

def qual(mode: Nat) -> String:
  match mode:
    case 0n:
      "BB_DEV V d"
    case m:
      "static V x"

def fn.head(mode: Nat, k: Nat, +v: S.Tm, ty: Bool) -> K.Code:
  K.c5(K.t(qual(mode)), K.CN{k}, K.t("("), K.c2(K.params(K.lams.q(v), 0n, "", ty), K.void0(K.qs.live(K.lams.q(v)))), K.t(")"))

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
    case GB{labs, ars, bl, bk, dn}:
      DX{K.GX{labs, ars, bl, Nil{}, List.length(&2, S.Q, K.lams.q(v)), k, k}, mode, k, plv(K.lams.q(v), 0n), forky, loopy}

def fn.pick(plain: Bool, i: String, b: GB, +mode: Nat, +k: Nat, +v: S.Tm, forky: List<&2, Nat>, loopy: List<&2, Nat>) -> K.Code:
  match plain:
    case True{}:
      K.c4(fn.head(mode, k, v, True{}), K.t(" { for (;;) { "), st(fuel(), ST{dx.of(b, mode, k, v, forky, loopy), K.lams.b(v)}), K.t("} }\n"))
    case False{}:
      K.c4(fn.head(mode, k, v, True{}), K.t(" { return "), K.t(i), K.t("; }\n"))

def fn.go(+i: String, b: GB, mode: Nat, k: Nat, v: S.Tm, forky: List<&2, Nat>, loopy: List<&2, Nat>) -> K.Code:
  fn.pick(String.is_empty(i), i, b, mode, k, v, forky, loopy)

# Def k's function in a mode: Base's arithmetic by C's, else its body.
def fn(+b: GB, mode: Nat, +k: Nat, forky: List<&2, Nat>, loopy: List<&2, Nat>) -> K.Code:
  fn.go(K.intr(nm(gb.dn(b), k)), b, mode, k, K.body.at(gb.bk(b), k), forky, loopy)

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

def def.ty(d: Maybe<&2, S.Def>) -> S.Tm:
  match d:
    case Some{S.Def{T, v}}:
      T
    case None{}:
      S.Rfl{}

# def k is fit for the device, the defs it calls aside
def lok(+b: GB, sc: List<&2, Nat>, +k: Nat) -> Bool:
  Bool.and(ty.ok(def.ty(List.get(&2, S.Def, gb.bk(b), k)), sc), Bool.not(bad(fn(b, 0n, k, Nil{}, Nil{}))))

def keep.ok(ks: List<&2, Nat>, +b: GB, +sc: List<&2, Nat>) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      cons.if(lok(b, sc, k), k, keep.ok(r, b, sc))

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

# The defs the GPU lane takes: for each def called with a `!` that is
# fit with every def it may call, those defs.
def devs.go(js: List<&2, Nat>, +okl: List<&2, Nat>, +b: GB) -> List<&2, Nat>:
  match js:
    case Nil{}:
      Nil{}
    case Con{j, r}:
      devs.add(dreach(fuel(), [j], Nil{}, gb.bk(b), gb.dn(b)), okl, devs.go(r, okl, b))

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
      cons.if(loops(b, k), k, loopy.of(r, b))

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
      forky.step(r, cons.if(Bool.and(Bool.not(K.has(fk, j)), Bool.and(Bool.not(is.intr(gb.dn(b), j)), meets(stc(fuel(), K.body.at(gb.bk(b), j), Nil{}), Con{999999n, fk}))), j, fk), b)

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
      K.c3(fn.head(mode, k, K.body.at(gb.bk(b), k), False{}), K.t(";\n"), heads(r, b, mode))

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

def xcase(forks: Bool, +k: Nat, +ar: Nat) -> K.Code:
  match forks:
    case True{}:
      K.c5(K.c3(K.t("case "), K.CN{k}, K.t(": return x")), K.CN{k}, K.t("("), K.args.code(aargs(ar, 0n, "a[", "]")), K.t("); "))
    case False{}:
      K.c5(K.c3(K.t("case "), K.CN{k}, K.t(": return bb_task(")), K.CN{k}, K.t(", "), K.CN{ar}, K.t(", a); "))

# where a `!` call starts: a def that forks is expanded, another is one task
def xcases(ks: List<&2, Nat>, +ars: List<&2, Nat>, +fk: List<&2, Nat>) -> K.Code:
  match ks:
    case Nil{}:
      K.CE{}
    case Con{+k, r}:
      K.c2(xcase(K.has(fk, k), k, ar.at(ars, k)), xcases(r, ars, fk))

def minus(js: List<&2, Nat>, +ds: List<&2, Nat>) -> List<&2, Nat>:
  match js:
    case Nil{}:
      Nil{}
    case Con{+j, r}:
      cons.if(Bool.not(K.has(ds, j)), j, minus(r, ds))

# What the GPU lane adds to a program. devs: the defs it has code for.
# pre: what the host's C starts with. extra: the expansions and the
# tables, after the host's defs. gpu: the device's file (OUT.gpu.cu), ""
# where there is no such def. cpu: the defs called with a `!` that it
# does not take.
type Plan is Data:
  Plan{+devs: List<&2, Nat>, +pre: String, +extra: String, +gpu: String, +cpu: List<&2, Nat>}

def plan.f(+b: GB, +ds: List<&2, Nat>, +fk: List<&2, Nat>, +lp: List<&2, Nat>, +ma: String, cpu: List<&2, Nat>, head: String, tail: String) -> Plan:
  Plan{ds, "#define BB_GPU 1\n#define BB_MAXA " ++ ma ++ "\n",
    K.flat(K.c5(heads(fk, b, 1n), fns(fk, b, 1n, fk, lp),
      K.c3(K.t("static V bb_x(uint32_t fid, V* a) { switch (fid) { "), xcases(ds, gb.ars(b), fk), K.t("default: return IMM(0); } }\n")),
      K.c3(K.t("static V bb_f(uint32_t fid, V* a) { switch (fid) { "), cases(ds, gb.ars(b), "f", "a[", "]"), K.t("default: return IMM(0); } }\n")), K.CE{}), ""),
    head ++ "#define BB_MAXA " ++ ma ++ "\n" ++ K.flat(K.c3(heads(ds, b, 0n), fns(ds, b, 0n, Nil{}, Nil{}),
      K.c3(K.t("BB_DEV V bb_dispatch(uint32_t fid, const V* a) { switch (fid) { "), cases(ds, gb.ars(b), "d", "BB_IN(a[", "])"), K.t("default: return IMM(0); } }\n"))), tail),
    cpu}

def plan.e(none: Bool, +b: GB, +ds: List<&2, Nat>, cpu: List<&2, Nat>, head: String, tail: String) -> Plan:
  match none:
    case True{}:
      Plan{Nil{}, "", "", "", cpu}
    case False{}:
      plan.f(b, ds, forky.it(List.length(&2, Nat, ds), ds, Nil{}, b), loopy.of(ds, b), Nat.show(maxar(ds, gb.ars(b))), cpu, head, tail)

def plan.d(+b: GB, +ds: List<&2, Nat>, js: List<&2, Nat>, head: String, tail: String) -> Plan:
  plan.e(List.is_empty(&2, Nat, ds), b, ds, minus(js, ds), head, tail)

def plan.b(+b: GB, +sc: List<&2, Nat>, +js: List<&2, Nat>, head: String, tail: String) -> Plan:
  plan.d(b, devs.go(js, keep.ok(dreach(fuel(), js, Nil{}, gb.bk(b), gb.dn(b)), b, sc), b), js, head, tail)

# The GPU lane's part of the program whose main is def k. head and tail:
# the runtime's text for the device's file (rt/gpu_head.cu, gpu_tail.cu).
def plan(+bk: S.Book, dn: List<&2, String>, +g: E.Glo, k: Nat, head: String, tail: String) -> Plan:
  plan.b(GB{K.labs.of(g), K.ars.of(bk), K.bl.of(g), bk, dn}, scal(E.glo.types(g), K.bl.of(g)), bangs.all(bk, 0n, K.reach(10000000n, [k], Nil{}, bk), Nil{}), head, tail)

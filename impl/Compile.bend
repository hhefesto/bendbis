import Base
import ../Spec.bend as S
import ./Elab.bend as E
import ./Map.bend as M

# The compiler: a checked book to C.
#
# A def is a C function of its live parameters; a variable is a C local
# named by its level (v0, v1, ..); what is erased is not there. A
# constructor is a node of its live fields, or a number where it has
# none; a Nat and a U32 are numbers; a type with one constructor of one
# live field is that field. A match is a switch on the tag that takes the
# node apart, freeing it where it has one owner. A binder used n times is
# counted n-1 times more where it is bound, and dropped there where n is
# 0; so every use is a move. A lambda is a closure, lifted to a function;
# a parallel let forks its later calls as tasks.

# Code, as a rope: text, a number, two codes, a function to lift out,
# nothing; and CX, what the GPU lane has no code for.
type Code is Data:
  CS{+s: String}
  CN{+n: Nat}
  CC{+a: Code, +b: Code}
  CH{+c: Code}
  CE{}
  CX{}

def c2(a: Code, b: Code) -> Code:
  CC{a, b}

def c3(a: Code, b: Code, c: Code) -> Code:
  CC{a, CC{b, c}}

def c4(a: Code, b: Code, c: Code, d: Code) -> Code:
  CC{a, CC{b, CC{c, d}}}

def c5(a: Code, b: Code, c: Code, d: Code, e: Code) -> Code:
  CC{a, CC{b, CC{c, CC{d, e}}}}

def t(s: String) -> Code:
  CS{s}

def flat(c: Code, acc: String) -> String:
  match c:
    case CS{s}:
      String.append(s, acc)
    case CN{n}:
      String.append(Nat.show(n), acc)
    case CC{a, b}:
      flat(a, flat(b, acc))
    case CH{h}:
      acc
    case CE{}:
      acc
    case CX{}:
      acc

# the functions lifted out of c, an inner one before the one it is in
def lifted(c: Code, acc: String) -> String:
  match c:
    case CC{a, b}:
      lifted(a, lifted(b, acc))
    case CH{+h}:
      lifted(h, flat(h, acc))
    case o:
      acc

# a variable, by its level
def v(l: Nat) -> Code:
  CC{CS{"v"}, CN{l}}

def join(cs: List<&2, Code>, +sep: String) -> Code:
  match cs:
    case Nil{}:
      CE{}
    case Con{c, Nil{}}:
      c
    case Con{c, Con{d, r}}:
      CC{c, CC{CS{sep}, join(Con{d, r}, sep)}}

# Labels
# ------

# what a constructor is at run time: kind 0 a node (or its tag, with no
# live field), 1 Zero, 2 Succ, 3 U32, 4 its one field; its tag; its live
# fields; whether it is Print
type LI is Data:
  LI{+kind: Nat, +tag: Nat, +nl: Nat, +pr: Bool}

def live.n(qs: List<&2, Nat>) -> Nat:
  match qs:
    case Nil{}:
      0n
    case Con{q, r}:
      Nat.add(Bool.pick(Nat, Nat.is_eq(q, 0n), 0n, 1n), live.n(r))

def li.kind(+lab: Nat, +bl: E.BL, one: Bool, +nl: Nat) -> Nat:
  E.pkn(Nat.is_eq(lab, E.bl.get(bl, 8n)), 1n, E.pkn(Nat.is_eq(lab, E.bl.get(bl, 9n)), 2n, E.pkn(Bool.or(Nat.is_eq(lab, E.bl.get(bl, 0n)), Nat.is_eq(lab, E.bl.get(bl, 13n))), 3n,
    E.pkn(Bool.and(one, Nat.is_eq(nl, 1n)), 4n, 0n))))

def li.cs(cs: List<&2, E.CI>, +tag: Nat, +bl: E.BL, +one: Bool, +pr: Nat) -> List<&2, LI>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{E.CI{n, +lab, +fs}, r}:
      Con{LI{li.kind(lab, bl, one, live.n(fs)), tag, live.n(fs), Nat.is_eq(lab, pr)}, li.cs(r, 1n+tag, bl, one, pr)}

def one(cs: List<&2, E.CI>) -> Bool:
  match cs:
    case Con{c, Nil{}}:
      True{}
    case o:
      False{}

# every constructor's entry, in the order of the labels (from 10n)
def li.all(ts: List<&2, E.TI>, +bl: E.BL, +pr: Nat) -> List<&2, LI>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{E.TI{k, +cs}, r}:
      List.append(&2, LI, li.cs(cs, 0n, bl, one(cs), pr), li.all(r, bl, pr))

def li.at(ls: List<&2, LI>, lab: Nat) -> LI:
  Maybe.default(&2, LI, List.get(&2, LI, ls, Nat.sub(lab, 10n)), LI{0n, 0n, 0n, False{}})

# Counting
# --------

def live(q: S.Q) -> Bool:
  S.q.live(q)

def if0(c: Bool, n: Nat) -> Nat:
  match c:
    case True{}:
      n
    case False{}:
      0n

def hit(a: Nat, b: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(a, b), 1n, 0n)

# a lambda that is a value holds a variable once, however often it uses it
def cnt.lam(binder: Bool, n: Nat) -> Nat:
  match binder:
    case True{}:
      n
    case False{}:
      Nat.min(1n, n)

# The times variable i is used when t runs. A lambda that is a value
# holds what it uses once; a lambda of a match's tree (tr) is a binder,
# and a match's branches are alternatives.
def cnt(t: S.Tm, +i: Nat, +tr: Bool) -> Nat:
  match t:
    case S.Var{j}:
      hit(i, j)
    case S.Ann{x, T}:
      cnt(x, i, False{})
    case S.Let{q, a, b}:
      Nat.add(if0(live(q), cnt(a, i, False{})), cnt(b, 1n+i, False{}))
    case S.Lam{q, b}:
      cnt.lam(Bool.or(tr, Bool.not(live(q))), cnt(b, 1n+i, Bool.and(tr, True{})))
    case S.Ap{q, a, x}:
      Nat.add(cnt(a, i, S.takes(S.head(a))), if0(live(q), cnt(x, i, False{})))
    case S.Tup{q, a, b}:
      Nat.add(if0(live(q), cnt(a, i, False{})), cnt(b, i, False{}))
    case S.Prj{h}:
      cnt(h, i, True{})
    case S.Mat{k, h, m}:
      Nat.max(cnt(h, i, True{}), cnt(m, i, True{}))
    case S.Rwt{e, p, b}:
      Nat.add(cnt(e, i, False{}), cnt(b, i, False{}))
    case o:
      0n

def has(xs: List<&2, Nat>, k: Nat) -> Bool:
  S.mem(xs, k)

def add1(+xs: List<&2, Nat>, +k: Nat) -> List<&2, Nat>:
  Bool.pick(List<&2, Nat>, has(xs, k), xs, Con{k, xs})

# The levels of the variables t uses from outside: those at index k or
# more, where d binders stand outside.
def fv(t: S.Tm, +k: Nat, +d: Nat, +acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case S.Var{+j}:
      Bool.pick(List<&2, Nat>, Nat.is_ge(j, k), add1(acc, Nat.sub(Nat.sub(d, 1n), Nat.sub(j, k))), acc)
    case S.Ann{x, T}:
      fv(x, k, d, acc)
    case S.Let{q, a, b}:
      fv(b, 1n+k, d, Bool.pick(List<&2, Nat>, live(q), fv(a, k, d, acc), acc))
    case S.Lam{q, b}:
      fv(b, 1n+k, d, acc)
    case S.Ap{q, a, x}:
      fv(a, k, d, Bool.pick(List<&2, Nat>, live(q), fv(x, k, d, acc), acc))
    case S.Tup{q, a, b}:
      fv(b, k, d, Bool.pick(List<&2, Nat>, live(q), fv(a, k, d, acc), acc))
    case S.Prj{h}:
      fv(h, k, d, acc)
    case S.Mat{j, h, m}:
      fv(h, k, d, fv(m, k, d, acc))
    case S.Rwt{e, p, b}:
      fv(e, k, d, fv(b, k, d, acc))
    case o:
      acc

# Shapes
# ------

# the quantities of a term's leading lambdas, and what is under them
def lams.q(t: S.Tm) -> List<&2, S.Q>:
  match t:
    case S.Lam{q, b}:
      Con{q, lams.q(b)}
    case o:
      Nil{}

def lams.b(t: S.Tm) -> S.Tm:
  match t:
    case S.Lam{q, b}:
      lams.b(b)
    case o:
      o

def qs.live(qs: List<&2, S.Q>) -> Nat:
  match qs:
    case Nil{}:
      0n
    case Con{q, r}:
      Nat.add(Bool.pick(Nat, live(q), 1n, 0n), qs.live(r))

def word.add(ok: Bool, bit: Bool, rest: Nat) -> Nat:
  match ok rest:
    case True{} 1n+n:
      1n+Nat.add(Bool.pick(Nat, bit, 1n, 0n), Nat.mul(2n, n))
    case o r:
      0n

# a U32's Word, if every bit is written out: its number + 1, else 0
def word.lit(t: S.Tm, +tru: Nat, +fls: Nat) -> Nat:
  match t:
    case S.Tup{q, l, S.Lab{z}}:
      1n
    case S.Tup{q, l, S.Tup{p, S.Tup{o, S.Lab{+b}, S.Lab{z}}, S.Tup{r, w, e}}}:
      word.add(Bool.or(Nat.is_eq(b, tru), Nat.is_eq(b, fls)), Nat.is_eq(b, tru), word.lit(w, tru, fls))
    case o:
      0n

# a constructor's fields: the live ones' terms
def pay.live(t: S.Tm) -> List<&2, S.Tm>:
  match t:
    case S.Tup{q, a, b}:
      Bool.pick(List<&2, S.Tm>, live(q), Con{a, pay.live(b)}, pay.live(b))
    case o:
      Nil{}

# The translation
# ---------------

# labs: the constructors. ars: each def's live parameters. devs: the defs
# the GPU lane has code for. d: the
# binders in scope. k: the def. h: where in the def we are, as a number.
type GX is Data:
  GX{+labs: List<&2, LI>, +ars: List<&2, Nat>, +bl: E.BL, +devs: List<&2, Nat>, +d: Nat, +k: Nat, +h: Nat}

def gx.d(g: GX) -> Nat:
  match g:
    case GX{labs, ars, bl, devs, d, k, h}:
      d

def gx.h(g: GX) -> Nat:
  match g:
    case GX{labs, ars, bl, devs, d, k, h}:
      h

def gx.k(g: GX) -> Nat:
  match g:
    case GX{labs, ars, bl, devs, d, k, h}:
      k

def gx.li(g: GX, lab: Nat) -> LI:
  match g:
    case GX{labs, ars, bl, devs, d, k, h}:
      li.at(labs, lab)

def gx.ar(g: GX, j: Nat) -> Nat:
  match g:
    case GX{labs, ars, bl, devs, d, k, h}:
      Maybe.default(&2, Nat, List.get(&2, Nat, ars, j), 0n)

def gx.bl(g: GX, i: Nat) -> Nat:
  match g:
    case GX{labs, ars, bl, devs, d, k, h}:
      E.bl.get(bl, i)

# the GPU lane has code for def j
def gx.dev(g: GX, j: Nat) -> Bool:
  match g:
    case GX{labs, ars, bl, devs, d, k, h}:
      S.mem(devs, j)

# one binder more
def gx.up(g: GX) -> GX:
  match g:
    case GX{labs, ars, bl, devs, d, k, h}:
      GX{labs, ars, bl, devs, 1n+d, k, h}

def gx.ups(n: Nat, g: GX) -> GX:
  match n:
    case 0n:
      g
    case 1n+p:
      gx.ups(p, gx.up(g))

# the i-th part of where we are
def gx.at(g: GX, i: Nat) -> GX:
  match g:
    case GX{labs, ars, bl, devs, d, k, h}:
      GX{labs, ars, bl, devs, d, k, Nat.mod(Nat.add(Nat.mul(h, 31n), 1n+i), 4294967291n)}

# what a binder used n times needs where it is bound
def fix(+l: Nat, n: Nat) -> Code:
  match n:
    case 0n:
      c3(t("drop("), v(l), t("); "))
    case 1n:
      CE{}
    case 2n+m:
      c5(t("dupn("), v(l), t(", "), CN{1n+m}, t("); "))

def fix.q(q: S.Q, l: Nat, n: Nat) -> Code:
  match q:
    case S.Q0{}:
      CE{}
    case o:
      fix(l, n)

def args.code(cs: List<&2, Code>) -> Code:
  join(cs, ", ")

def aps(cs: List<&2, Code>, f: Code) -> Code:
  match cs:
    case Nil{}:
      f
    case Con{c, r}:
      aps(r, c5(t("ap("), f, t(", "), c, t(")")))

def apply(f: Code, cs: List<&2, Code>) -> Code:
  aps(cs, f)

def call.go(all: Bool, few: Bool, +j: Nat, +ar: Nat, +cs: List<&2, Code>, n: Nat) -> Code:
  match all few:
    case True{} f:
      c5(t("f"), CN{j}, t("("), args.code(cs), t(")"))
    case False{} True{}:
      c5(c3(t("pap((void*)f"), CN{j}, t(", ")), CN{ar}, t(", "), CN{n}, c3(Bool.pick(Code, List.is_empty(&2, Code, cs), CE{}, t(", ")), args.code(cs), t(")")))
    case False{} False{}:
      apply(c5(t("f"), CN{j}, t("("), args.code(List.take(&2, Code, cs, ar)), t(")")), List.drop(&2, Code, cs, ar))

# a call of def j on its live arguments cs: all it takes, fewer, or more
def call(+j: Nat, +ar: Nat, +cs: List<&2, Code>, +n: Nat) -> Code:
  call.go(Nat.is_eq(n, ar), Nat.is_lt(n, ar), j, ar, cs, n)

# n_'s fields from place i on
def sets(cs: List<&2, Code>, +i: Nat, +off: Nat) -> Code:
  match cs:
    case Nil{}:
      CE{}
    case Con{c, r}:
      c5(c3(t("n_->f["), CN{Nat.add(i, off)}, t("] = ")), c, t("; "), sets(r, 1n+i, off), CE{})

# a node with tag and fields cs
def mk(+tag: Nat, +cs: List<&2, Code>, +n: Nat) -> Code:
  match n:
    case 0n:
      c3(t("IMM("), CN{tag}, t(")"))
    case 1n:
      c5(t("mk1("), CN{tag}, t(", "), args.code(cs), t(")"))
    case 2n:
      c5(t("mk2("), CN{tag}, t(", "), args.code(cs), t(")"))
    case 3n:
      c5(t("mk3("), CN{tag}, t(", "), args.code(cs), t(")"))
    case m:
      c5(c5(t("({ N* n_ = node("), CN{tag}, t(", "), CN{n}, t("); ")), sets(cs, 0n, 0n), t("(V)n_; })"), CE{}, CE{})

# levels as C locals taken from a closure
def caps.get(ls: List<&2, Nat>, +i: Nat) -> Code:
  match ls:
    case Nil{}:
      CE{}
    case Con{l, r}:
      c5(c3(t("V "), v(l), t(" = P(c)->f[")), CN{i}, t("]; "), caps.get(r, 1n+i), CE{})

def caps.dup(ls: List<&2, Nat>) -> Code:
  match ls:
    case Nil{}:
      CE{}
    case Con{l, r}:
      c4(t("rdup("), v(l), t("); "), caps.dup(r))

def caps.vs(ls: List<&2, Nat>) -> List<&2, Code>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{l, r}:
      Con{v(l), caps.vs(r)}

# what each captured variable needs inside a lambda whose body is b,
# under the lambda's own binder
def caps.fix(ls: List<&2, Nat>, +b: S.Tm, +d: Nat) -> Code:
  match ls:
    case Nil{}:
      CE{}
    case Con{+l, r}:
      c2(fix(l, cnt(b, Nat.sub(d, l), False{})), caps.fix(r, b, d))

type GO is Data:
  GTm{+g: GX, +t: S.Tm}
  GSp{+g: GX, +h: S.Tm, +xs: List<&2, S.Arg>, +takes: Bool}
  GS2{+tree: Bool, +g: GX, +h: S.Tm, +xs: List<&2, S.Arg>}
  GCl{+g: GX, +j: Nat, +cs: Code}
  GAs{+g: GX, +xs: List<&2, S.Arg>, +i: Nat}
  GFs{+g: GX, +ts: List<&2, S.Tm>, +i: Nat}
  GCt{+g: GX, +li: LI, +p: S.Tm}
  GU3{+g: GX, +n: Nat, +w: S.Tm}
  GLam{+g: GX, +b: S.Tm, +caps: List<&2, Nat>}
  GMt{+g: GX, +tree: S.Tm, +xs: List<&2, S.Arg>, +pre: Nat}
  GMk{+g: GX, +li: LI, +chain: S.Tm, +s: Code, +later: List<&2, S.Arg>, +d0: Nat, +bound: List<&2, S.Arg>}
  GAr{+g: GX, +li: LI, +arm: S.Tm, +s: Code, +later: List<&2, S.Arg>, +d0: Nat, +bound: List<&2, S.Arg>, +lev: List<&2, Nat>}
  GPa{+g: GX, +h: S.Tm, +tup: S.Tm}
  GPb{+g: GX, +cs: List<&2, S.Tm>, +b: S.Tm, +m: Nat}
  GPf{+g: GX, +cs: List<&2, S.Tm>, +j: Nat}
  GPj{+g: GX, +cs: List<&2, S.Tm>, +j: Nat}
  GBg{+g: GX, +h: S.Tm, +xs: List<&2, S.Arg>, +b: S.Tm}
  GBh{+dev: Bool, +g: GX, +j: Nat, +cs: Code, +b: S.Tm}

# A list of codes is a code with a mark between them: GAs and GFs answer
# CC{first, CC{CE, rest}}; unl takes them apart.
def unl(c: Code) -> List<&2, Code>:
  match c:
    case CC{a, CC{CE{}, r}}:
      Con{a, unl(r)}
    case o:
      Nil{}

def lst(a: Code, r: Code) -> Code:
  CC{a, CC{CE{}, r}}

def arg.lvl(a: S.Arg, d: Nat) -> Nat:
  match a:
    case S.Arg{q, S.Var{i}}:
      Nat.sub(Nat.sub(d, 1n), i)
    case o:
      0n

# is t a match's tree on its variables: lambdas, then a pair match
def is.tree(t: S.Tm) -> Bool:
  match t:
    case S.Lam{q, b}:
      is.tree(b)
    case S.Prj{S.Mat{k, h, m}}:
      True{}
    case S.Prj{S.Efq{}}:
      True{}
    case o:
      False{}

def all.vars(xs: List<&2, S.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{S.Arg{q, S.Var{i}}, r}:
      all.vars(r)
    case o:
      False{}

def pre.n(t: S.Tm) -> Nat:
  match t:
    case S.Lam{q, b}:
      1n+pre.n(b)
    case o:
      0n

# the first n lambdas' quantities, and what is under them
def lams.qn(n: Nat, t: S.Tm) -> List<&2, S.Q>:
  match n t:
    case 1n+p S.Lam{q, b}:
      Con{q, lams.qn(p, b)}
    case m o:
      Nil{}

def lams.bn(n: Nat, t: S.Tm) -> S.Tm:
  match n t:
    case 1n+p S.Lam{q, b}:
      lams.bn(p, b)
    case m o:
      o

def first.lab(t: S.Tm) -> Nat:
  match t:
    case S.Prj{S.Mat{k, h, m}}:
      k
    case o:
      0n

def chain.of(t: S.Tm) -> S.Tm:
  match t:
    case S.Prj{c}:
      c
    case o:
      S.Efq{}

def hd.tm(ts: List<&2, S.Tm>) -> S.Tm:
  match ts:
    case Nil{}:
      S.Rfl{}
    case Con{x, r}:
      x

# the spine's arguments xs (variables at depth d0) as new locals from level l
def rens(xs: List<&2, S.Arg>, +d0: Nat, +l: Nat) -> Code:
  match xs:
    case Nil{}:
      CE{}
    case Con{S.Arg{q, x}, r}:
      c2(Bool.pick(Code, live(q), c5(t("V "), v(l), t(" = "), v(arg.lvl(S.Arg{q, x}, d0)), t("; ")), CE{}), rens(r, d0, 1n+l))

def decl.vs(ls: List<&2, Nat>) -> Code:
  match ls:
    case Nil{}:
      CE{}
    case Con{l, r}:
      c4(t("V "), v(l), t("; "), decl.vs(r))

def take.vs(ls: List<&2, Nat>, +s: Code, +i: Nat, +dup: Bool) -> Code:
  match ls:
    case Nil{}:
      CE{}
    case Con{l, r}:
      c5(c3(v(l), t(" = "), Bool.pick(Code, dup, t("rdup("), CE{})), c4(t("P("), s, t(")->f["), CN{i}), Bool.pick(Code, dup, t("]); "), t("]; ")), take.vs(r, s, 1n+i, dup), CE{})

# a node's live fields into the levels ls, the node let go
def open(ls: List<&2, Nat>, +s: Code) -> Code:
  match ls:
    case Nil{}:
      CE{}
    case Con{+l, +r}:
      c5(decl.vs(Con{l, r}), c3(t("if (uniq("), s, t(")) { ")), c4(take.vs(Con{l, r}, s, 0n, False{}), t("node_free(P("), s, t(")); } else { ")), c4(take.vs(Con{l, r}, s, 0n, True{}), t("unshare("), s, t("); } ")), CE{})

def arm.one(ls: List<&2, Nat>, +e: Code) -> Code:
  match ls:
    case Con{l, r}:
      c5(t("V "), v(l), t(" = "), e, t("; "))
    case Nil{}:
      CE{}

# an arm's fields out of the scrutinee: by the constructor's kind
def arm.open(kind: Nat, ls: List<&2, Nat>, +s: Code) -> Code:
  match kind:
    case 1n:
      CE{}
    case 2n:
      arm.one(ls, c2(s, t(" - 2")))
    case 3n:
      arm.one(ls, c3(t("u32_word("), s, t(")")))
    case 4n:
      arm.one(ls, s)
    case k:
      open(ls, s)

# what each binder (a quantity and, as a Var, its level) needs: its uses
# in b, which stands under d binders
def fixes(bs: List<&2, S.Arg>, +b: S.Tm, +d: Nat) -> Code:
  match bs:
    case Nil{}:
      CE{}
    case Con{S.Arg{q, S.Var{+l}}, r}:
      c2(fix.q(q, l, cnt(b, Nat.sub(Nat.sub(d, 1n), l), False{})), fixes(r, b, d))
    case Con{o, r}:
      fixes(r, b, d)

# the binders a run of lambdas makes, from level l
def binders(qs: List<&2, S.Q>, +l: Nat) -> List<&2, S.Arg>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, r}:
      Con{S.Arg{q, S.Var{l}}, binders(r, 1n+l)}

# a parallel let's handler: how many calls it takes, and its body
def par.n(h: S.Tm) -> Nat:
  match h:
    case S.Lam{q, S.Prj{g}}:
      1n+par.n(g)
    case S.Lam{q, S.Lam{p, b}}:
      2n
    case o:
      0n

def par.b(h: S.Tm) -> S.Tm:
  match h:
    case S.Lam{q, S.Prj{g}}:
      par.b(g)
    case S.Lam{q, S.Lam{p, b}}:
      b
    case o:
      S.Rfl{}

# the n calls of a parallel let's pair
def comps(n: Nat, t: S.Tm) -> List<&2, S.Tm>:
  match n t:
    case 2n S.Tup{q, a, b}:
      [a, b]
    case 1n+m S.Tup{q, a, b}:
      Con{a, comps(m, b)}
    case m o:
      Nil{}

def qs1(n: Nat) -> List<&2, S.Q>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{S.Q1{}, qs1(m)}

# the joins of the tasks from j on, into the levels after d
def joins(cs: List<&2, S.Tm>, +j: Nat, +d: Nat) -> Code:
  match cs:
    case Nil{}:
      CE{}
    case Con{y, r}:
      c5(c3(t("V "), v(Nat.add(d, j)), t(" = join_(&t")), CN{j}, t("); "), joins(r, 1n+j, d), CE{})

# a task's arguments, as a C array of BB_MAXA words
def task.args(cs: List<&2, Code>) -> Code:
  match cs:
    case Nil{}:
      t("(V[BB_MAXA]){0}")
    case Con{c, r}:
      c3(t("(V[BB_MAXA]){"), args.code(Con{c, r}), t("}"))

# f!(xs), f a def the GPU lane has code for, on all its arguments: the
# runtime runs it on the GPU, or here where there is none. Else the
# plain call.
def bang.code(all: Bool, +j: Nat, +cs: List<&2, Code>, plain: Code) -> Code:
  match all:
    case True{}:
      c5(c5(t("rt_bang("), CN{j}, t(", "), CN{List.length(&2, Code, cs)}, t(", ")), task.args(cs), t(")"), CE{}, CE{})
    case False{}:
      plain

def alen(xs: List<&2, S.Arg>) -> Nat:
  List.length(&2, S.Arg, xs)

def cg(+f: Nat, op: GO) -> Code:
  match f op:
    case 0n o:
      t("IMM(0)")
    case 1n+n GTm{g, S.Var{i}}:
      v(Nat.sub(Nat.sub(gx.d(g), 1n), i))
    case 1n+n GTm{g, S.Ref{j}}:
      call(j, gx.ar(g, j), Nil{}, 0n)
    case 1n+n GTm{g, S.Ann{x, ty}}:
      cg(n, GTm{g, x})
    case 1n+n GTm{g, S.Let{S.Q0{}, S.Lab{3n}, b}}:
      cg(n, GBg{gx.up(g), S.head(b), S.args(b, Nil{}), b})
    case 1n+n GBg{g, S.Ref{j}, xs, b}:
      cg(n, GBh{gx.dev(g, j), g, j, cg(n, GAs{g, xs, 0n}), b})
    case 1n+n GBg{g, h, xs, b}:
      cg(n, GTm{g, b})
    case 1n+n GBh{True{}, g, j, cs, b}:
      bang.code(Nat.is_eq(List.length(&2, Code, unl(cs)), gx.ar(g, j)), j, unl(cs), cg(n, GTm{g, b}))
    case 1n+n GBh{False{}, g, j, cs, b}:
      cg(n, GTm{g, b})
    case 1n+n GTm{g, S.Let{S.Q0{}, a, b}}:
      cg(n, GTm{gx.up(g), b})
    case 1n+n GTm{g, S.Let{q, a, b}}:
      c5(c3(t("({ V "), v(gx.d(g)), t(" = ")), cg(n, GTm{gx.at(g, 0n), a}), t("; "), fix(gx.d(g), cnt(b, 0n, False{})), c2(cg(n, GTm{gx.at(gx.up(g), 1n), b}), t("; })")))
    case 1n+n GTm{g, S.Lam{S.Q0{}, b}}:
      cg(n, GTm{gx.up(g), b})
    case 1n+n GTm{g, S.Lam{q, b}}:
      cg(n, GLam{g, b, fv(b, 1n, gx.d(g), Nil{})})
    case 1n+n GLam{g, b, caps}:
      c5(CH{c5(c5(t("static V l"), CN{gx.k(g)}, t("_"), CN{gx.h(g)}, t("(V c, V ")), c2(v(gx.d(g)), t(") { ")),
            c4(caps.get(caps, 1n), t("if (uniq(c)) node_free(P(c)); else { "), caps.dup(caps), t("unshare(c); } ")),
            c3(caps.fix(caps, b, gx.d(g)), fix(gx.d(g), cnt(b, 0n, False{})), t("return ")),
            c2(cg(n, GTm{gx.at(gx.up(g), 0n), b}), t("; }\n")))},
        c5(t("({ N* n_ = node(CLO, "), CN{1n+List.length(&2, Nat, caps)}, t("); n_->f[0] = (V)l"), CN{gx.k(g)}, c3(t("_"), CN{gx.h(g)}, t("; "))),
        sets(caps.vs(caps), 0n, 1n), t("(V)n_; })"), CE{})
    case 1n+n GTm{g, S.Ap{q, a, x}}:
      cg(n, GSp{g, S.head(a), S.args(S.Ap{q, a, x}, Nil{}), S.takes(S.head(a))})
    case 1n+n GSp{g, S.Ref{j}, xs, tk}:
      cg(n, GCl{g, j, cg(n, GAs{g, xs, 0n})})
    case 1n+n GCl{g, j, cs}:
      call(j, gx.ar(g, j), unl(cs), List.length(&2, Code, unl(cs)))
    case 1n+n GSp{g, S.Prj{h}, Con{S.Arg{q, S.Tup{r, a, b}}, Nil{}}, True{}}:
      c3(t("({ "), cg(n, GPa{g, h, S.Tup{r, a, b}}), t(" })"))
    case 1n+n GSp{g, tr, xs, True{}}:
      cg(n, GS2{Bool.and(is.tree(tr), all.vars(xs)), g, tr, xs})
    case 1n+n GS2{True{}, g, tr, xs}:
      cg(n, GMt{g, tr, xs, pre.n(tr)})
    case 1n+n GS2{False{}, g, h, xs}:
      apply(cg(n, GTm{gx.at(g, 0n), h}), unl(cg(n, GAs{g, xs, 1n})))
    case 1n+n GSp{g, h, xs, False{}}:
      apply(cg(n, GTm{gx.at(g, 0n), h}), unl(cg(n, GAs{g, xs, 1n})))
    case 1n+n GAs{g, Nil{}, i}:
      CE{}
    case 1n+n GAs{g, Con{S.Arg{S.Q0{}, x}, r}, i}:
      cg(n, GAs{g, r, 1n+i})
    case 1n+n GAs{g, Con{S.Arg{q, x}, r}, i}:
      lst(cg(n, GTm{gx.at(g, i), x}), cg(n, GAs{g, r, 1n+i}))
    case 1n+n GFs{g, Nil{}, i}:
      CE{}
    case 1n+n GFs{g, Con{x, r}, i}:
      lst(cg(n, GTm{gx.at(g, i), x}), cg(n, GFs{g, r, 1n+i}))
    case 1n+n GTm{g, S.Tup{q, S.Lab{k}, p}}:
      cg(n, GCt{g, gx.li(g, k), p})
    case 1n+n GCt{g, LI{1n, tag, nl, pr}, p}:
      t("IMM(0)")
    case 1n+n GCt{g, LI{2n, tag, nl, pr}, S.Tup{q, a, e}}:
      c3(t("("), cg(n, GTm{gx.at(g, 0n), a}), t(" + 2)"))
    case 1n+n GCt{g, LI{3n, tag, nl, pr}, S.Tup{q, w, e}}:
      cg(n, GU3{g, word.lit(w, gx.bl(g, 3n), gx.bl(g, 4n)), w})
    case 1n+n GU3{g, 0n, w}:
      c3(t("word_u32("), cg(n, GTm{gx.at(g, 0n), w}), t(")"))
    case 1n+n GU3{g, 1n+m, w}:
      c3(t("IMMU("), CN{m}, t("u)"))
    case 1n+n GCt{g, LI{4n, tag, nl, pr}, p}:
      cg(n, GTm{gx.at(g, 0n), hd.tm(pay.live(p))})
    case 1n+n GCt{g, LI{k, tag, nl, True{}}, S.Tup{q, a, S.Tup{r, b, e}}}:
      c5(t("({ io_print("), cg(n, GTm{gx.at(g, 0n), a}), t("); "), cg(n, GTm{gx.at(g, 1n), b}), t("; })"))
    case 1n+n GCt{g, LI{k, tag, nl, pr}, p}:
      mk(tag, unl(cg(n, GFs{g, pay.live(p), 0n})), nl)
    case 1n+n GTm{g, S.Rwt{e, p, b}}:
      c5(t("({ drop("), cg(n, GTm{gx.at(g, 0n), e}), t("); "), cg(n, GTm{gx.at(g, 1n), b}), t("; })"))
    case 1n+n GTm{g, S.Lab{k}}:
      c3(t("IMM("), CN{k}, t(")"))
    case 1n+n GTm{g, o}:
      t("IMM(0)")
    case 1n+n GMt{g, tr, xs, pre}:
      c5(t("({ V r_; "), rens(List.take(&2, S.Arg, xs, pre), gx.d(g), gx.d(g)),
        cg(n, GMk{gx.ups(pre, g), gx.li(g, first.lab(lams.b(tr))), chain.of(lams.b(tr)), v(arg.lvl(Maybe.default(&2, S.Arg, List.get(&2, S.Arg, xs, pre), S.Arg{S.Q1{}, S.Rfl{}}), gx.d(g))),
          List.drop(&2, S.Arg, xs, 1n+pre), gx.d(g), binders(List.take(&2, S.Q, lams.q(tr), pre), gx.d(g))}),
        t("r_; })"), CE{})
    case 1n+n GMk{g, LI{1n, tag, nl, pr}, S.Mat{k, h, S.Mat{j, i, e}}, s, later, d0, bound}:
      c5(c3(t("if ("), s, t(" == IMM(0)) { ")), cg(n, GAr{gx.at(g, 0n), LI{1n, tag, nl, pr}, h, s, later, d0, bound, Nil{}}),
        t("} else { "), cg(n, GAr{gx.at(g, 1n), LI{2n, tag, nl, pr}, i, s, later, d0, bound, Nil{}}), t("} "))
    case 1n+n GMk{g, LI{3n, tag, nl, pr}, S.Mat{k, h, e}, s, later, d0, bound}:
      cg(n, GAr{g, LI{3n, tag, nl, pr}, h, s, later, d0, bound, Nil{}})
    case 1n+n GMk{g, LI{4n, tag, nl, pr}, S.Mat{k, h, e}, s, later, d0, bound}:
      cg(n, GAr{g, LI{4n, tag, nl, pr}, h, s, later, d0, bound, Nil{}})
    case 1n+n GMk{g, LI{9n, tag, nl, pr}, S.Efq{}, s, later, d0, bound}:
      CE{}
    case 1n+n GMk{g, li, S.Efq{}, s, later, d0, bound}:
      t("r_ = IMM(0); ")
    case 1n+n GMk{g, LI{0n, tag, nl, pr}, S.Mat{k, h, m}, s, later, d0, bound}:
      c5(c3(t("switch (TAG("), s, t(")) { ")), cg(n, GMk{g, LI{9n, 0n, 0n, pr}, S.Mat{k, h, m}, s, later, d0, bound}), t("default: __builtin_unreachable(); } "), CE{}, CE{})
    case 1n+n GMk{g, LI{9n, tag, nl, pr}, S.Mat{k, h, m}, s, later, d0, bound}:
      c5(c3(t("case "), CN{tag}, t(": { ")), cg(n, GAr{gx.at(g, tag), gx.li(g, k), h, s, later, d0, bound, Nil{}}), t("} break; "),
        cg(n, GMk{g, LI{9n, 1n+tag, nl, pr}, m, s, later, d0, bound}), CE{})
    case 1n+n GMk{g, li, o, s, later, d0, bound}:
      CE{}
    case 1n+n GAr{g, li, S.Prj{S.Lam{S.Q0{}, b}}, s, later, d0, bound, lev}:
      cg(n, GAr{gx.up(g), li, b, s, later, d0, bound, lev})
    case 1n+n GAr{g, li, S.Prj{S.Lam{q, b}}, s, later, d0, bound, lev}:
      cg(n, GAr{gx.up(g), li, b, s, later, d0, Con{S.Arg{q, S.Var{gx.d(g)}}, bound}, Con{gx.d(g), lev}})
    case 1n+n GAr{g, LI{kind, tag, nl, pr}, S.Mat{z, rest, e}, s, later, d0, bound, lev}:
      c5(arm.open(kind, List.reverse(&2, Nat, lev), s), rens(later, d0, gx.d(g)),
        fixes(List.append(&2, S.Arg, bound, binders(lams.qn(alen(later), rest), gx.d(g))), lams.bn(alen(later), rest), Nat.add(gx.d(g), alen(later))),
        t("r_ = "), c2(cg(n, GTm{gx.ups(alen(later), g), lams.bn(alen(later), rest)}), t("; ")))
    case 1n+n GAr{g, li, o, s, later, d0, bound, lev}:
      CE{}
    case 1n+n GPa{g, h, tup}:
      cg(n, GPb{g, comps(par.n(h), tup), par.b(h), par.n(h)})
    case 1n+n GPb{g, Con{x, r}, b, m}:
      c5(c2(t("int s_ = rt_seq(); "), cg(n, GPf{g, r, 1n})), c5(t("V "), v(gx.d(g)), t(" = "), cg(n, GTm{gx.at(g, 8n), x}), t("; ")), cg(n, GPj{g, r, 1n}),
        fixes(binders(qs1(m), gx.d(g)), b, Nat.add(gx.d(g), m)), c2(cg(n, GTm{gx.at(gx.ups(m, g), 9n), b}), t(";")))
    case 1n+n GPb{g, Nil{}, b, m}:
      t("IMM(0);")
    case 1n+n GPf{g, Nil{}, j}:
      CE{}
    case 1n+n GPf{g, Con{y, r}, j}:
      c5(cg(n, GPf{g, r, 1n+j}), c3(t("Task t"), CN{j}, t("; if (unlikely(!s_)) fork_(&t")), CN{j}, t(", "), c2(cg(n, GTm{gx.at(g, Nat.add(20n, j)), S.Lam{S.Q1{}, S.shift(y, 0n, 1n)}}), t("); ")))
    case 1n+n GPj{g, Nil{}, j}:
      CE{}
    case 1n+n GPj{g, Con{y, r}, j}:
      c5(c3(t("V "), v(Nat.add(gx.d(g), j)), t(" = likely(s_) ? ")), cg(n, GTm{gx.at(g, Nat.add(40n, j)), y}), c3(t(" : join_(&t"), CN{j}, t("); ")), cg(n, GPj{g, r, 1n+j}), CE{})
# Defs
# ----

# the C of a def Base spells out bit by bit, on its parameters v0, v1
type KVS is Data:
  KVS{+k: String, +v: String}

def intr.go(xs: List<&2, KVS>, +n: String) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{KVS{k, v}, r}:
      Bool.pick(String, String.eq(k, n), v, intr.go(r, n))

def intr(+n: String) -> String:
  intr.go([KVS{"Nat.add", "NAT_ADD(v0, v1)"}, KVS{"Nat.sub", "nat_sub(v0, v1)"}, KVS{"Nat.mul", "NAT_MUL(v0, v1)"}, KVS{"Nat.divmod", "mk2(0, nat_div(v0, v1), nat_mod(v0, v1))"},
    KVS{"Nat.div", "nat_div(v0, v1)"}, KVS{"Nat.mod", "nat_mod(v0, v1)"}, KVS{"Nat.cmp", "cmp3(v0, v1)"},
    KVS{"Nat.double", "NAT_DBL(v0)"}, KVS{"Nat.min", "(v0 < v1 ? v0 : v1)"}, KVS{"Nat.max", "(v0 < v1 ? v1 : v0)"},
    KVS{"U32.add", "U32_ADD(v0, v1)"}, KVS{"U32.sub", "U32_SUB(v0, v1)"},
    KVS{"U32.mul", "U32_MUL(v0, v1)"}, KVS{"U32.div", "u32_div(v0, v1)"}, KVS{"U32.mod", "u32_mod(v0, v1)"},
    KVS{"U32.and", "(v0 & v1)"}, KVS{"U32.or", "(v0 | v1)"}, KVS{"U32.xor", "U32_XOR(v0, v1)"},
    KVS{"U32.not", "U32_NOT(v0)"}, KVS{"U32.shl", "U32_SHL(v0)"}, KVS{"U32.shr", "U32_SHR(v0)"},
    KVS{"U32.shln", "u32_shln(v0, v1)"}, KVS{"U32.shrn", "u32_shrn(v0, v1)"}, KVS{"U32.cmp", "cmp3(v0, v1)"},
    KVS{"U32.inc", "U32_INC(v0)"}, KVS{"U32.to_nat", "U32_NAT(v0)"}, KVS{"U32.from_nat", "NAT_U32(v0)"},
    KVS{"U32.to_f32", "FV((float)U(v0))"}, KVS{"F32.to_u32", "f32_to_u32(v0)"}, KVS{"F32.from_nat", "FV((float)NUM(v0))"}, KVS{"F32.bits", "v0"},
    KVS{"F32.add", "FV(F(v0) + F(v1))"}, KVS{"F32.sub", "FV(F(v0) - F(v1))"}, KVS{"F32.mul", "FV(F(v0) * F(v1))"}, KVS{"F32.div", "FV(F(v0) / F(v1))"},
    KVS{"F32.mod", "FV((float)fmod(F(v0), F(v1)))"}, KVS{"F32.pow", "FV((float)pow(F(v0), F(v1)))"}, KVS{"F32.atan2", "FV((float)atan2(F(v0), F(v1)))"},
    KVS{"F32.neg", "FV(-F(v0))"}, KVS{"F32.abs", "FV((float)fabs(F(v0)))"}, KVS{"F32.sqrt", "FV((float)sqrt(F(v0)))"}, KVS{"F32.exp", "FV((float)exp(F(v0)))"}, KVS{"F32.log", "FV((float)log(F(v0)))"}, KVS{"F32.log2", "FV((float)log2(F(v0)))"},
    KVS{"F32.log10", "FV((float)log10(F(v0)))"}, KVS{"F32.sin", "FV((float)sin(F(v0)))"}, KVS{"F32.cos", "FV((float)cos(F(v0)))"}, KVS{"F32.tan", "FV((float)tan(F(v0)))"},
    KVS{"F32.asin", "FV((float)asin(F(v0)))"}, KVS{"F32.acos", "FV((float)acos(F(v0)))"}, KVS{"F32.atan", "FV((float)atan(F(v0)))"}, KVS{"F32.sinh", "FV((float)sinh(F(v0)))"},
    KVS{"F32.cosh", "FV((float)cosh(F(v0)))"}, KVS{"F32.tanh", "FV((float)tanh(F(v0)))"}, KVS{"F32.floor", "FV((float)floor(F(v0)))"}, KVS{"F32.ceil", "FV((float)ceil(F(v0)))"},
    KVS{"F32.trunc", "FV((float)trunc(F(v0)))"},
    KVS{"F32.is_eq", "IMM(F(v0) == F(v1))"}, KVS{"F32.is_ne", "IMM(F(v0) != F(v1))"}, KVS{"F32.is_lt", "IMM(F(v0) < F(v1))"}, KVS{"F32.is_le", "IMM(F(v0) <= F(v1))"},
    KVS{"F32.is_gt", "IMM(F(v0) > F(v1))"}, KVS{"F32.is_ge", "IMM(F(v0) >= F(v1))"}, KVS{"F32.show", "f32_show(v0)"}, KVS{"F32.read", "f32_read(v0)"},
    KVS{"F32.min", "(F(v0) < F(v1) ? v0 : v1)"}, KVS{"F32.max", "(F(v0) < F(v1) ? v1 : v0)"}, KVS{"F32.square", "FV(F(v0) * F(v0))"},
    KVS{"Array.new", "arr_new(v1, v2)"}, KVS{"Array.size", "arr_size(v1)"}, KVS{"Array.get", "arr_get(v1, v2)"}, KVS{"Array.get_unchecked", "arr_get(v1, v2)"},
    KVS{"Array.set", "arr_set(v1, v2, v3)"}, KVS{"Array.swap", "arr_swap(v1, v2, v3)"}, KVS{"Array.clone", "arr_clone(v1)"},
    KVS{"Array.atomic.add", "arr_atomic_add(v0, v1, v2)"}, KVS{"Array.atomic.min", "arr_atomic_min(v0, v1, v2)"}, KVS{"Array.atomic.max", "arr_atomic_max(v0, v1, v2)"}, KVS{"Array.atomic.and", "arr_atomic_and(v0, v1, v2)"}, KVS{"Array.atomic.or", "arr_atomic_or(v0, v1, v2)"}, KVS{"Array.atomic.xor", "arr_atomic_xor(v0, v1, v2)"}, KVS{"Array.atomic.exch", "arr_atomic_exch(v0, v1, v2)"}, KVS{"Array.atomic.fadd", "arr_atomic_fadd(v0, v1, v2)"},
    KVS{"Array.atomic.cas", "arr_atomic_cas(v0, v1, v2, v3)"}], n)

def params(qs: List<&2, S.Q>, +l: Nat, +sep: String, +ty: Bool) -> Code:
  match qs:
    case Nil{}:
      CE{}
    case Con{S.Q0{}, r}:
      params(r, 1n+l, sep, ty)
    case Con{q, r}:
      c4(t(sep), Bool.pick(Code, ty, c2(t("V "), v(l)), t("V")), CE{}, params(r, 1n+l, ", ", ty))

def void0(n: Nat) -> Code:
  match n:
    case 0n:
      t("void")
    case m:
      CE{}

# what the C compiler is told of a def's parameters: one whose type is a
# number's (U32, Nat, a datatype with no live field: nums) is odd, no
# pointer, so nothing of it is counted, dropped or looked into
def knows(T: S.Tm, +l: Nat, +nums: List<&2, Nat>) -> Code:
  match T:
    case S.All{S.Q0{}, a, b}:
      knows(b, 1n+l, nums)
    case S.All{q, S.Ref{k}, b}:
      c2(Bool.pick(Code, has(nums, k), c3(t("NUM_("), v(l), t("); ")), CE{}), knows(b, 1n+l, nums))
    case S.All{q, a, b}:
      knows(b, 1n+l, nums)
    case o:
      CE{}

def def.go(plain: Bool, +g: GX, +k: Nat, +v: S.Tm, +i: String, kn: Code) -> Code:
  match plain:
    case True{}:
      c5(c5(t("static V f"), CN{k}, t("("), c2(params(lams.q(v), 0n, "", True{}), void0(qs.live(lams.q(v)))), t(") { ")),
        c2(kn, fixes(binders(lams.q(v), 0n), lams.b(v), gx.d(g))), t("return "), cg(100000n, GTm{g, lams.b(v)}), t("; }\n"))
    case False{}:
      c5(c5(t("static V f"), CN{k}, t("("), params(lams.q(v), 0n, "", True{}), t(") { return ")), t(i), t("; }\n"), CE{}, CE{})

# a def's C: its prototype, or (body) the functions lifted out of it and
# itself
def def.c(+labs: List<&2, LI>, +ars: List<&2, Nat>, +bl: E.BL, devs: List<&2, Nat>, +k: Nat, +v: S.Tm, +name: String, T: S.Tm, nums: List<&2, Nat>) -> Code:
  def.go(String.is_empty(intr(name)), GX{labs, ars, bl, devs, List.length(&2, S.Q, lams.q(v)), k, k}, k, v, intr(name), knows(T, 0n, nums))

def proto(+k: Nat, +v: S.Tm) -> Code:
  c5(t("static V f"), CN{k}, t("("), c2(params(lams.q(v), 0n, "", False{}), void0(qs.live(lams.q(v)))), t(");\n"))

# Reach
# -----

def refs(t: S.Tm, acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case S.Ref{k}:
      Con{k, acc}
    case S.Ann{x, u}:
      refs(x, acc)
    case S.Let{q, a, b}:
      refs(a, refs(b, acc))
    case S.Lam{q, b}:
      refs(b, acc)
    case S.Ap{q, a, x}:
      refs(a, refs(x, acc))
    case S.Tup{q, a, b}:
      refs(a, refs(b, acc))
    case S.Prj{h}:
      refs(h, acc)
    case S.Mat{k, h, m}:
      refs(h, refs(m, acc))
    case S.Rwt{e, p, b}:
      refs(e, refs(b, acc))
    case o:
      acc

def def.body(d: Maybe<&2, S.Def>) -> S.Tm:
  match d:
    case Some{S.Def{T, b}}:
      b
    case None{}:
      S.Rfl{}

def body.at(bk: S.Book, k: Nat) -> S.Tm:
  def.body(List.get(&2, S.Def, bk, k))

def reach.next(seen: Bool, +k: Nat, r: List<&2, Nat>, bk: S.Book) -> List<&2, Nat>:
  match seen:
    case True{}:
      r
    case False{}:
      refs(body.at(bk, k), r)

def reach.seen(seen: Bool, k: Nat, s: List<&2, Nat>) -> List<&2, Nat>:
  match seen:
    case True{}:
      s
    case False{}:
      Con{k, s}

# the defs a run of the defs in todo may call
def reach(+f: Nat, todo: List<&2, Nat>, +seen: List<&2, Nat>, +bk: S.Book) -> List<&2, Nat>:
  match f todo:
    case 0n o:
      seen
    case 1n+g Nil{}:
      seen
    case 1n+g Con{+k, r}:
      reach(g, reach.next(has(seen, k), k, r, bk), reach.seen(has(seen, k), k, seen), bk)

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
      Bool.and(Nat.is_eq(live.n(fs), 0n), all.dead(r))

def hd.lab(cs: List<&2, E.CI>) -> Nat:
  match cs:
    case Nil{}:
      0n
    case Con{E.CI{n, lab, fs}, r}:
      lab

# the datatypes (their defs' places) that are U32, Nat, or have no live
# field in any constructor: their values are numbers, never a node
def scal(ts: List<&2, E.TI>, +bl: E.BL) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{E.TI{k, +cs}, r}:
      cons.if(Bool.or(all.dead(cs), Bool.or(Nat.is_eq(hd.lab(cs), E.bl.get(bl, 8n)), Nat.is_eq(hd.lab(cs), E.bl.get(bl, 0n)))), k, scal(r, bl))

# Programs
# --------

def ars.of(bk: S.Book) -> List<&2, Nat>:
  match bk:
    case Nil{}:
      Nil{}
    case Con{S.Def{T, b}, r}:
      Con{qs.live(lams.q(b)), ars.of(r)}

def protos(bk: S.Book, +k: Nat, +seen: List<&2, Nat>) -> Code:
  match bk:
    case Nil{}:
      CE{}
    case Con{S.Def{T, b}, r}:
      c2(Bool.pick(Code, has(seen, k), proto(k, b), CE{}), protos(r, 1n+k, seen))

def def.put(+c: Code, acc: String) -> String:
  lifted(c, flat(c, acc))

def def.text(live: Bool, labs: List<&2, LI>, ars: List<&2, Nat>, bl: E.BL, devs: List<&2, Nat>, k: Nat, b: S.Tm, name: String, T: S.Tm, nums: List<&2, Nat>, acc: String) -> String:
  match live:
    case True{}:
      def.put(def.c(labs, ars, bl, devs, k, b, name, T, nums), acc)
    case False{}:
      acc

def defs.text(bk: S.Book, ns: List<&2, String>, +k: Nat, +seen: List<&2, Nat>, +labs: List<&2, LI>, +ars: List<&2, Nat>, +bl: E.BL, +devs: List<&2, Nat>, +nums: List<&2, Nat>, +skip: List<&2, Nat>, end: String) -> String:
  match bk ns:
    case Con{S.Def{T, b}, r} Con{n, nr}:
      def.text(Bool.and(has(seen, k), Bool.not(has(skip, k))), labs, ars, bl, devs, k, b, n, T, nums, defs.text(r, nr, 1n+k, seen, labs, ars, bl, devs, nums, skip, end))
    case o p:
      end

def main.text(io: Bool, +k: Nat) -> String:
  match io:
    case True{}:
      "static V rt_main(void) { rt_io(f" ++ Nat.show(k) ++ "()); return IMM(0); }\n"
    case False{}:
      "static V rt_main(void) { drop(f" ++ Nat.show(k) ++ "()); return IMM(0); }\n"

def prog.go(rt: String, +bk: S.Book, dn: List<&2, String>, +seen: List<&2, Nat>, labs: List<&2, LI>, bl: E.BL, +k: Nat, io: Bool, devs: List<&2, Nat>, pre: String, extra: String, nums: List<&2, Nat>, skip: List<&2, Nat>) -> String:
  pre ++ rt ++ "\n" ++ flat(protos(bk, 0n, seen), defs.text(bk, dn, 0n, seen, labs, ars.of(bk), bl, devs, nums, skip, extra ++ main.text(io, k)))

# every constructor's entry
def labs.of(g: E.Glo) -> List<&2, LI>:
  match g:
    case E.Glo{names, types, laws, +bl}:
      li.all(types, bl, E.lab.of(M.get(E.GE, names, "#Print")))

def bl.of(g: E.Glo) -> E.BL:
  match g:
    case E.Glo{names, types, laws, bl}:
      bl

# The C of a checked book: rt (the runtime's text), then the defs main
# may call, then main's start. io: main is an IO. devs: the defs the GPU
# lane has code for; pre and extra: its text before the runtime and
# after the defs (Gpu.bend makes the three). skip: the defs whose C is in
# extra already (the number lane's), so not written here.
def program(rt: String, +bk: S.Book, dn: List<&2, String>, +g: E.Glo, +k: Nat, io: Bool, devs: List<&2, Nat>, pre: String, extra: String, skip: List<&2, Nat>) -> String:
  prog.go(rt, bk, dn, reach(10000000n, [k], Nil{}, bk), labs.of(g), bl.of(g), k, io, devs, pre, extra, scal(E.glo.types(g), bl.of(g)), skip)


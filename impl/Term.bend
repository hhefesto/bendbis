import Base
import ../Spec.bend as S
import ./Compile.bend as K

# Two checks on a def's live part, as the compiler sees it (a match's
# branches are alternatives; a lambda that is a value holds what it uses
# once):
#
# - affine: a plain binder is used at most once on any path, an erased
#   one never;
# - shrinking: a def's call of itself passes its parameters unchanged
#   until one is a smaller part of its own parameter, by upstream's rule
#   (below).

def le1(n: Nat) -> Bool:
  Nat.is_le(n, 1n)

def bind.ok(q: S.Q, n: Nat) -> Bool:
  match q:
    case S.Q0{}:
      Nat.is_eq(n, 0n)
    case S.Q1{}:
      le1(n)
    case S.Q2{}:
      True{}

def or.dead(q: S.Q, b: Bool) -> Bool:
  match q:
    case S.Q0{}:
      True{}
    case o:
      b

def affine(t: S.Tm) -> Bool:
  match t:
    case S.Ann{x, T}:
      affine(x)
    case S.Let{+q, v, +b}:
      Bool.and(or.dead(q, affine(v)), Bool.and(bind.ok(q, K.cnt(b, 0n, False{})), affine(b)))
    case S.Lam{q, +b}:
      Bool.and(bind.ok(q, K.cnt(b, 0n, False{})), affine(b))
    case S.Ap{q, a, x}:
      Bool.and(affine(a), or.dead(q, affine(x)))
    case S.Tup{q, a, b}:
      Bool.and(or.dead(q, affine(a)), affine(b))
    case S.Prj{h}:
      affine(h)
    case S.Mat{k, h, m}:
      Bool.and(affine(h), affine(m))
    case S.Rwt{e, p, b}:
      Bool.and(affine(e), affine(b))
    case o:
      True{}

# Shrinking
# ---------

# The rule is upstream's (bend.ts: infer-ref and term_descend). The def's
# own equation is kept as its tree is walked: a column for each
# parameter, at first the parameter itself and, after a match on a
# parameter or on a field, the constructor matched on its fields. A call
# of the def by itself is read against the columns left to right: each
# argument the same as its column until one is smaller. An erased column
# is passed over.
#
# An argument is the same as a column when it is that pattern. It is
# smaller when it is the column's constructor on fields that are each the
# same or smaller (one at least smaller), or when it is the same as, or
# smaller than, one of the column's fields. So a written constant counts
# only where a match has put that very constructor in the column: f(0n)
# in f's own 0n case is the same, not smaller, and f(0n) under no match
# is neither.

# What a term is to the columns: nothing known (PU); a parameter, or a
# field of a matched one, by its number (PV); a constructor on its fields
# (PC). PF and PE chain a constructor's fields, and the def's columns.
type Pt is Data:
  PU{}
  PV{+i: Nat}
  PC{+k: Nat, +fs: Pt}
  PF{+x: Pt, +r: Pt}
  PE{}

def pt.at(env: List<&2, Pt>, i: Nat) -> Pt:
  Maybe.default(&2, Pt, List.get(&2, Pt, env, i), PU{})

# pay: t is a constructor's fields
def pt.tm(t: S.Tm, +env: List<&2, Pt>, pay: Bool) -> Pt:
  match t pay:
    case S.Var{i} False{}:
      pt.at(env, i)
    case S.Ann{x, T} False{}:
      pt.tm(x, env, False{})
    case S.Tup{q, S.Lab{k}, p} False{}:
      PC{k, pt.tm(p, env, True{})}
    case S.Tup{q, a, b} True{}:
      PF{pt.tm(a, env, False{}), pt.tm(b, env, True{})}
    case o True{}:
      PE{}
    case o False{}:
      PU{}

def arg.pt(a: S.Arg, env: List<&2, Pt>) -> Pt:
  match a:
    case S.Arg{q, x}:
      pt.tm(x, env, False{})

def pt.len(p: Pt) -> Nat:
  match p:
    case PF{x, r}:
      1n+pt.len(r)
    case o:
      0n

# a's fields, if a is constructor k on n fields
def pt.same(a: Pt, k: Nat, n: Nat) -> Pt:
  match a:
    case PC{j, +fs}:
      Bool.pick(Pt, Bool.and(Nat.is_eq(j, k), Nat.is_eq(pt.len(fs), n)), fs, PU{})
    case o:
      PU{}

# p with variable v made kx
def pt.sub(p: Pt, +v: Nat, +kx: Pt) -> Pt:
  match p:
    case PV{+i}:
      Bool.pick(Pt, Nat.is_eq(i, v), kx, PV{i})
    case PC{k, fs}:
      PC{k, pt.sub(fs, v, kx)}
    case PF{x, r}:
      PF{pt.sub(x, v, kx), pt.sub(r, v, kx)}
    case o:
      o

# n new variables, from number u
def pv.from(n: Nat, +u: Nat) -> Pt:
  match n:
    case 0n:
      PE{}
    case 1n+m:
      PF{PV{u}, pv.from(m, 1n+u)}

# What is asked of a column p. An answer is 0 the same, 1 smaller, 2
# neither. Each question is asked once, and no field is looked at after
# the one that settles it, as upstream's loop stops.
# - DA: a against p.
# - DF: fs against p's fields left, one by one. ord: the answer so far;
#   j: the next field's place; h: the last field's answer. The whole
#   answer is 0 or 1 as above, 3 if fs is not the same constructor's
#   fields, 4 + i if field i is neither (the first such).
# - DS: a against p's fields once DF has answered r: r where it is 0 or
#   1; else 1 if a is the same as, or smaller than, one of the fields
#   (but the field DF found neither), else 2.
# - DN: the same past some fields. e: 1 the next field is the one DF
#   found neither, more than 1 it is e - 1 further on, 0 it is behind or
#   there is none; h: the last field's answer.
type DO is Data:
  DA{+a: Pt}
  DF{+fs: Pt, +ord: Nat, +j: Nat, +h: Nat}
  DS{+a: Pt, +r: Nat}
  DN{+a: Pt, +e: Nat, +h: Nat}

def ds(p: Pt, op: DO) -> Nat:
  match p op:
    case PV{i} DA{PV{j}}:
      Bool.pick(Nat, Nat.is_eq(i, j), 0n, 2n)
    case PC{k, +pf} DA{+a}:
      ds(pf, DS{a, ds(pf, DF{pt.same(a, k, pt.len(pf)), 0n, 0n, 0n})})
    case o DA{a}:
      2n
    case o DF{fs, ord, j, 2n}:
      Nat.add(3n, j)
    case PF{x, r} DF{PF{ax, ar}, ord, j, h}:
      ds(r, DF{ar, Nat.max(ord, h), 1n+j, ds(x, DA{ax})})
    case PE{} DF{PE{}, ord, j, h}:
      Nat.max(ord, h)
    case o DF{fs, ord, j, h}:
      3n
    case o DS{a, 0n}:
      0n
    case o DS{a, 1n}:
      1n
    case PF{x, r} DS{a, 4n}:
      ds(r, DN{a, 0n, 2n})
    case PF{x, r} DS{+a, n}:
      ds(r, DN{a, Nat.sub(n, 4n), ds(x, DA{a})})
    case o DS{a, n}:
      2n
    case o DN{a, e, 0n}:
      1n
    case o DN{a, e, 1n}:
      1n
    case PF{x, r} DN{a, 1n, h}:
      ds(r, DN{a, 0n, 2n})
    case PF{x, r} DN{+a, e, h}:
      ds(r, DN{a, Nat.sub(e, 1n), ds(x, DA{a})})
    case o DN{a, e, h}:
      2n

def call.step(+c: Nat, rest: Bool) -> Bool:
  Bool.or(Nat.is_eq(c, 1n), Bool.and(Nat.is_eq(c, 0n), rest))

# the call's arguments xs against the columns cs
def call.ok(cs: Pt, xs: List<&2, S.Arg>, +env: List<&2, Pt>) -> Bool:
  match cs xs:
    case PF{PU{}, cr} Con{a, r}:
      call.ok(cr, r, env)
    case PF{c, cr} Con{a, r}:
      call.step(ds(c, DA{arg.pt(a, env)}), call.ok(cr, r, env))
    case o e:
      False{}

def pts(xs: List<&2, S.Arg>, +env: List<&2, Pt>) -> List<&2, Pt>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{a, r}:
      Con{arg.pt(a, env), pts(r, env)}

# Where the walk is: what each binder in scope is (the innermost first),
# the def's columns, and the next new variable's number.
type CX is Data:
  CX{+env: List<&2, Pt>, +cols: Pt, +nu: Nat}

def cx.env(cx: CX) -> List<&2, Pt>:
  match cx:
    case CX{env, cols, nu}:
      env

def cx.cols(cx: CX) -> Pt:
  match cx:
    case CX{env, cols, nu}:
      cols

# one more binder, which is p
def cx.bind(cx: CX, p: Pt) -> CX:
  match cx:
    case CX{env, cols, nu}:
      CX{Con{p, env}, cols, nu}

# the binders ps, the first outermost
def cx.push(ps: List<&2, Pt>, cx: CX) -> CX:
  match ps:
    case Nil{}:
      cx
    case Con{p, r}:
      cx.push(r, cx.bind(cx, p))

# In the arm of constructor l on n fields, where the matched term is s:
# if s is a variable of the columns, it is l on n new variables there.
def cx.arm(cx: CX, s: Pt, l: Nat, +n: Nat) -> CX:
  match cx s:
    case CX{env, cols, +nu} PV{v}:
      CX{env, pt.sub(cols, v, PC{l, pv.from(n, nu)}), Nat.add(nu, n)}
    case c o:
      c

# and what the arm's n field binders are
def arm.fs(cx: CX, s: Pt, n: Nat) -> Pt:
  match cx s:
    case CX{env, cols, nu} PV{v}:
      pv.from(n, nu)
    case c o:
      PE{}

# an arm's field binders: how many
def arm.n(t: S.Tm) -> Nat:
  match t:
    case S.Prj{S.Lam{q, b}}:
      1n+arm.n(b)
    case o:
      0n

def fs.hd(fs: Pt) -> Pt:
  match fs:
    case PF{x, r}:
      x
    case o:
      PU{}

def fs.tl(fs: Pt) -> Pt:
  match fs:
    case PF{x, r}:
      r
    case o:
      PE{}

# a def's columns, of its parameters' quantities: an erased one is PU
def cols.of(qs: List<&2, S.Q>, +j: Nat) -> Pt:
  match qs:
    case Nil{}:
      PE{}
    case Con{S.Q0{}, r}:
      PF{PU{}, cols.of(r, 1n+j)}
    case Con{q, r}:
      PF{PV{j}, cols.of(r, 1n+j)}

def params(n: Nat, +j: Nat, env: List<&2, Pt>) -> List<&2, Pt>:
  match n:
    case 0n:
      env
    case 1n+p:
      params(p, 1n+j, Con{PV{j}, env})

# The walk. TT: a term. TS: a call's head h on its arguments xs; tree: h
# is a match's tree and xs are variables. TA: arguments. TC: a match's
# arms left, the matched term s, and what the binders after it are. TF:
# an arm past some of its field binders, fs those left.
type TO is Data:
  TT{+cx: CX, +t: S.Tm}
  TS{+cx: CX, +h: S.Tm, +xs: List<&2, S.Arg>, +tree: Bool}
  TA{+cx: CX, +xs: List<&2, S.Arg>}
  TC{+cx: CX, +c: S.Tm, +s: Pt, +later: List<&2, Pt>}
  TF{+cx: CX, +arm: S.Tm, +fs: Pt, +later: List<&2, Pt>}

def self(j: Nat, k: Nat, ok: Bool) -> Bool:
  Bool.or(Bool.not(Nat.is_eq(j, k)), ok)

def un(cx: CX) -> CX:
  cx.bind(cx, PU{})

def tm(+f: Nat, +k: Nat, op: TO) -> Bool:
  match f op:
    case 0n o:
      False{}
    case 1n+g TT{cx, S.Ref{j}}:
      Bool.not(Nat.is_eq(j, k))
    case 1n+g TT{cx, S.Ann{x, T}}:
      tm(g, k, TT{cx, x})
    # a let's binder is its value, as upstream's check has it
    case 1n+g TT{cx, S.Let{S.Q0{}, v, b}}:
      tm(g, k, TT{cx.bind(cx, pt.tm(v, cx.env(cx), False{})), b})
    case 1n+g TT{cx, S.Let{q, v, b}}:
      Bool.and(tm(g, k, TT{cx, v}), tm(g, k, TT{cx.bind(cx, pt.tm(v, cx.env(cx), False{})), b}))
    case 1n+g TT{cx, S.Lam{q, b}}:
      tm(g, k, TT{un(cx), b})
    case 1n+g TT{cx, S.Ap{q, a, x}}:
      tm(g, k, TS{cx, S.head(a), S.args(S.Ap{q, a, x}, Nil{}), Bool.and(K.is.tree(S.head(a)), K.all.vars(S.args(S.Ap{q, a, x}, Nil{})))})
    case 1n+g TS{cx, S.Ref{j}, xs, tr}:
      Bool.and(self(j, k, call.ok(cx.cols(cx), xs, cx.env(cx))), tm(g, k, TA{cx, xs}))
    case 1n+g TS{cx, t, xs, True{}}:
      tm(g, k, TC{cx.push(pts(List.take(&2, S.Arg, xs, K.pre.n(t)), cx.env(cx)), cx), K.chain.of(K.lams.b(t)), arg.pt(Maybe.default(&2, S.Arg, List.get(&2, S.Arg, xs, K.pre.n(t)), S.Arg{S.Q1{}, S.Rfl{}}), cx.env(cx)), pts(List.drop(&2, S.Arg, xs, 1n+K.pre.n(t)), cx.env(cx))})
    case 1n+g TS{cx, h, xs, False{}}:
      Bool.and(tm(g, k, TT{cx, h}), tm(g, k, TA{cx, xs}))
    case 1n+g TA{cx, Nil{}}:
      True{}
    case 1n+g TA{cx, Con{S.Arg{S.Q0{}, x}, r}}:
      tm(g, k, TA{cx, r})
    case 1n+g TA{cx, Con{S.Arg{q, x}, r}}:
      Bool.and(tm(g, k, TT{cx, x}), tm(g, k, TA{cx, r}))
    case 1n+g TC{cx, S.Mat{l, arm, m}, s, later}:
      Bool.and(tm(g, k, TF{cx.arm(cx, s, l, arm.n(arm)), arm, arm.fs(cx, s, arm.n(arm)), later}), tm(g, k, TC{cx, m, s, later}))
    case 1n+g TC{cx, c, s, later}:
      tm(g, k, TT{cx, c})
    case 1n+g TF{cx, S.Prj{S.Lam{q, b}}, fs, later}:
      tm(g, k, TF{cx.bind(cx, fs.hd(fs)), b, fs.tl(fs), later})
    case 1n+g TF{cx, S.Mat{z, rest, e}, fs, later}:
      Bool.and(tm(g, k, TT{cx.push(later, cx), K.lams.bn(List.length(&2, Pt, later), rest)}), tm(g, k, TT{cx, e}))
    case 1n+g TF{cx, o, fs, later}:
      tm(g, k, TT{cx, o})
    case 1n+g TT{cx, S.Tup{q, a, b}}:
      Bool.and(or.dead(q, tm(g, k, TT{cx, a})), tm(g, k, TT{cx, b}))
    case 1n+g TT{cx, S.Rwt{e, p, b}}:
      Bool.and(tm(g, k, TT{cx, e}), tm(g, k, TT{cx, b}))
    # a pair's match, or a match's arms, not on variables: what they bind
    # is nothing known
    case 1n+g TT{cx, S.Prj{h}}:
      tm(g, k, TT{cx, h})
    case 1n+g TT{cx, S.Mat{l, h, m}}:
      Bool.and(tm(g, k, TT{cx, h}), tm(g, k, TT{cx, m}))
    case 1n+g TT{cx, o}:
      True{}

# def k's calls of itself shrink
def shrinking(k: Nat, +v: S.Tm) -> Bool:
  tm(1000000n, k, TT{CX{params(K.pre.n(v), 0n, Nil{}), cols.of(K.lams.q(v), 0n), K.pre.n(v)}, K.lams.b(v)})

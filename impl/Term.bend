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
#   until one is a smaller part of its own parameter (a field of a match
#   on it, or of such a field).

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

# What a term is to the def's parameters: 0 nothing known; 1 + 16j + d a
# part of parameter j, d matches deep (d = 0: the parameter itself);
# 9999 a constant. A constructor on parts d deep is a part d - 1 deep.
def st.at(env: List<&2, Nat>, i: Nat) -> Nat:
  Maybe.default(&2, Nat, List.get(&2, Nat, env, i), 0n)

def st.d(s: Nat) -> Nat:
  Nat.mod(Nat.sub(s, 1n), 16n)

def st.j(s: Nat) -> Nat:
  Nat.div(Nat.sub(s, 1n), 16n)

def st.sub(+s: Nat) -> Nat:
  Bool.pick(Nat, Bool.or(Nat.is_eq(s, 0n), Nat.is_ge(st.d(s), 15n)), s, 1n+s)

def st.up(+s: Nat) -> Nat:
  Bool.pick(Nat, Bool.or(Nat.is_eq(s, 0n), Nat.is_eq(s, 9999n)), s, Bool.pick(Nat, Nat.is_eq(st.d(s), 0n), 0n, Nat.sub(s, 1n)))

def st.comb(+a: Nat, +b: Nat) -> Nat:
  Bool.pick(Nat, Bool.or(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)), 0n, Bool.pick(Nat, Nat.is_eq(a, 9999n), b, Bool.pick(Nat, Nat.is_eq(b, 9999n), a,
    Bool.pick(Nat, Nat.is_eq(st.j(a), st.j(b)), Nat.min(a, b), 0n))))

# pay: t is a constructor's fields
def st.tm(t: S.Tm, +env: List<&2, Nat>, pay: Bool) -> Nat:
  match t pay:
    case S.Var{i} False{}:
      st.at(env, i)
    case S.Tup{q, S.Lab{k}, p} False{}:
      st.up(st.tm(p, env, True{}))
    case S.Tup{S.Q0{}, a, b} True{}:
      st.tm(b, env, True{})
    case S.Tup{q, a, b} True{}:
      st.comb(st.tm(a, env, False{}), st.tm(b, env, True{}))
    case o True{}:
      9999n
    case o False{}:
      0n

# a constant stands where a matched part with no field stood: it counts
# as a smaller part of whatever parameter it is passed for (so a call on a
# written constant is taken to shrink, which upstream does not grant)
def st.fin(+s: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(s, 9999n), 0n, s)

def arg.st(a: S.Arg, env: List<&2, Nat>) -> Nat:
  match a:
    case S.Arg{q, x}:
      st.tm(x, env, False{})

# an argument at place i: 1 it is parameter i unchanged, 2 it is a
# smaller part of it, 0 neither
def sh.code(+s: Nat, +i: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(s, 9999n), 2n, Bool.pick(Nat, Nat.is_eq(s, Nat.add(1n, Nat.mul(16n, i))), 1n, Bool.pick(Nat, Bool.and(Nat.is_gt(s, Nat.add(1n, Nat.mul(16n, i))), Nat.is_le(s, Nat.add(16n, Nat.mul(16n, i)))), 2n, 0n)))

def hd.code(xs: List<&2, S.Arg>, env: List<&2, Nat>, i: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{a, r}:
      sh.code(arg.st(a, env), i)

# the arguments shrink: c is the code of the first
def shrinks(xs: List<&2, S.Arg>, c: Nat, +env: List<&2, Nat>, +i: Nat) -> Bool:
  match xs c:
    case Con{a, +r} 1n:
      shrinks(r, hd.code(r, env, 1n+i), env, 1n+i)
    case Con{a, r} 2n:
      True{}
    case o d:
      False{}

def sts(xs: List<&2, S.Arg>, +env: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{a, r}:
      Con{arg.st(a, env), sts(r, env)}

# env with the statuses ss bound, the first outermost
def push(ss: List<&2, Nat>, env: List<&2, Nat>) -> List<&2, Nat>:
  match ss:
    case Nil{}:
      env
    case Con{s, r}:
      push(r, Con{s, env})

def params(n: Nat, +j: Nat, env: List<&2, Nat>) -> List<&2, Nat>:
  match n:
    case 0n:
      env
    case 1n+p:
      params(p, 1n+j, Con{Nat.add(1n, Nat.mul(16n, j)), env})

type TO is Data:
  TT{+env: List<&2, Nat>, +t: S.Tm}
  TS{+env: List<&2, Nat>, +h: S.Tm, +xs: List<&2, S.Arg>, +tree: Bool}
  TA{+env: List<&2, Nat>, +xs: List<&2, S.Arg>}
  TC{+env: List<&2, Nat>, +c: S.Tm, +s: Nat, +later: List<&2, Nat>}
  TF{+env: List<&2, Nat>, +arm: S.Tm, +s: Nat, +later: List<&2, Nat>}
  TP{+env: List<&2, Nat>, +h: S.Tm}

def self(j: Nat, k: Nat, ok: Bool) -> Bool:
  Bool.or(Bool.not(Nat.is_eq(j, k)), ok)

def tm(+f: Nat, +k: Nat, op: TO) -> Bool:
  match f op:
    case 0n o:
      False{}
    case 1n+g TT{env, S.Ref{j}}:
      Bool.not(Nat.is_eq(j, k))
    case 1n+g TT{env, S.Ann{x, T}}:
      tm(g, k, TT{env, x})
    case 1n+g TT{env, S.Let{S.Q0{}, v, b}}:
      tm(g, k, TT{Con{0n, env}, b})
    case 1n+g TT{env, S.Let{q, v, b}}:
      Bool.and(tm(g, k, TT{env, v}), tm(g, k, TT{Con{0n, env}, b}))
    case 1n+g TT{env, S.Lam{q, b}}:
      tm(g, k, TT{Con{0n, env}, b})
    case 1n+g TT{env, S.Ap{q, a, x}}:
      tm(g, k, TS{env, S.head(a), S.args(S.Ap{q, a, x}, Nil{}), Bool.and(K.is.tree(S.head(a)), K.all.vars(S.args(S.Ap{q, a, x}, Nil{})))})
    case 1n+g TS{env, S.Ref{j}, xs, tr}:
      Bool.and(self(j, k, shrinks(xs, hd.code(xs, env, 0n), env, 0n)), tm(g, k, TA{env, xs}))
    case 1n+g TS{env, t, xs, True{}}:
      tm(g, k, TC{push(sts(List.take(&2, S.Arg, xs, K.pre.n(t)), env), env), K.chain.of(K.lams.b(t)), arg.st(Maybe.default(&2, S.Arg, List.get(&2, S.Arg, xs, K.pre.n(t)), S.Arg{S.Q1{}, S.Rfl{}}), env), sts(List.drop(&2, S.Arg, xs, 1n+K.pre.n(t)), env)})
    case 1n+g TS{env, S.Prj{h}, Con{S.Arg{q, S.Tup{r, a, b}}, Nil{}}, False{}}:
      Bool.and(tm(g, k, TT{env, S.Tup{r, a, b}}), tm(g, k, TP{env, h}))
    case 1n+g TS{env, h, xs, False{}}:
      Bool.and(tm(g, k, TT{env, h}), tm(g, k, TA{env, xs}))
    case 1n+g TA{env, Nil{}}:
      True{}
    case 1n+g TA{env, Con{S.Arg{S.Q0{}, x}, r}}:
      tm(g, k, TA{env, r})
    case 1n+g TA{env, Con{S.Arg{q, x}, r}}:
      Bool.and(tm(g, k, TT{env, x}), tm(g, k, TA{env, r}))
    case 1n+g TC{env, S.Mat{l, arm, m}, s, later}:
      Bool.and(tm(g, k, TF{env, arm, s, later}), tm(g, k, TC{env, m, s, later}))
    case 1n+g TC{env, c, s, later}:
      True{}
    case 1n+g TF{env, S.Prj{S.Lam{q, b}}, s, later}:
      tm(g, k, TF{Con{st.sub(s), env}, b, s, later})
    case 1n+g TF{env, S.Mat{z, rest, e}, s, later}:
      tm(g, k, TT{push(later, env), K.lams.bn(List.length(&2, Nat, later), rest)})
    case 1n+g TF{env, o, s, later}:
      True{}
    case 1n+g TP{env, S.Lam{q, S.Prj{h}}}:
      tm(g, k, TP{Con{0n, env}, h})
    case 1n+g TP{env, S.Lam{q, S.Lam{p, b}}}:
      tm(g, k, TT{Con{0n, Con{0n, env}}, b})
    case 1n+g TP{env, h}:
      True{}
    case 1n+g TT{env, S.Tup{q, a, b}}:
      Bool.and(or.dead(q, tm(g, k, TT{env, a})), tm(g, k, TT{env, b}))
    case 1n+g TT{env, S.Rwt{e, p, b}}:
      Bool.and(tm(g, k, TT{env, e}), tm(g, k, TT{env, b}))
    case 1n+g TT{env, o}:
      True{}

# def k's calls of itself shrink
def shrinking(k: Nat, +v: S.Tm) -> Bool:
  tm(1000000n, k, TT{params(K.pre.n(v), 0n, Nil{}), K.lams.b(v)})

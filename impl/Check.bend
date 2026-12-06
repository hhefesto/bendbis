import Base
import ../Spec.bend as S
import ./Eval.bend as E

# The checker: Spec.bend's typing rules, read as a procedure.
#
# A term is checked against a type or its type is inferred, and it comes
# back with the quantities its types ask for: on a call, the function
# type's; on a pair, the pair type's; on a lambda, erased where its type
# is. A match on variables (a tree applied to them) is checked against
# the goal abstracted over those variables, in their order.
#
# A let's body is checked with the let's value in scope, which is the
# rule's substitution.

type Ctx is Data:
  Ctx{+env: List<&2, E.V>, +tys: List<&2, E.V>, +l: Nat}

def ctx.bind(cx: Ctx, ty: E.V) -> Ctx:
  match cx:
    case Ctx{env, tys, +l}:
      Ctx{Con{E.var(l), env}, Con{ty, tys}, 1n+l}

def ctx.let(cx: Ctx, ty: E.V, v: E.V) -> Ctx:
  match cx:
    case Ctx{env, tys, l}:
      Ctx{Con{v, env}, Con{ty, tys}, l}

def ctx.env(cx: Ctx) -> List<&2, E.V>:
  match cx:
    case Ctx{env, tys, l}:
      env

def ctx.tys(cx: Ctx) -> List<&2, E.V>:
  match cx:
    case Ctx{env, tys, l}:
      tys

def ctx.l(cx: Ctx) -> Nat:
  match cx:
    case Ctx{env, tys, l}:
      l

def vt1() -> E.V:
  E.VTyp{E.VLab{1n}}

def vt2() -> E.V:
  E.VTyp{E.VLab{2n}}

def vq() -> E.V:
  E.VEnu{S.QS()}

# a term with its quantities set and its type, or a refusal
type TR is Data:
  TOk{+t: S.Tm, +ty: E.V}
  TNo{+m: Nat}

# Kinds
# -----

def kind.data(v: E.V) -> Bool:
  match v:
    case E.VTyp{E.VLab{2n}}:
      True{}
    case o:
      False{}

def sig.a(q: S.Q, b: Bool) -> Bool:
  match q:
    case S.Q1{}:
      b
    case o:
      True{}

def ref.ty(bk: E.BT, d: Maybe<&2, S.Def>) -> E.V:
  match d:
    case Some{S.Def{t, v}}:
      E.eval(bk, Nil{}, t)
    case None{}:
      E.VErr{}

def is.lvl(v: E.V, k: Nat) -> Bool:
  match v:
    case E.VVar{l, Nil{}}:
      Nat.is_eq(l, k)
    case o:
      False{}

# the type of the variable at level k
def lvl.ty(env: List<&2, E.V>, tys: List<&2, E.V>, +k: Nat) -> E.V:
  match env tys:
    case Con{v, r} Con{t, s}:
      Bool.pick(E.V, is.lvl(v, k), t, lvl.ty(r, s, k))
    case a b:
      E.VErr{}

# A type's values are data: it is a set of labels, an equality, a pair
# type of such, or a neutral type whose kind is Data.
def dt(+f: Nat, +bk: E.BT, +env: List<&2, E.V>, +tys: List<&2, E.V>, +l: Nat, v: E.V) -> Bool:
  match f v:
    case 0n o:
      False{}
    case 1n+g E.VEnu{ks}:
      True{}
    case 1n+g E.VEql{a, b, t}:
      True{}
    case 1n+g E.VSig{q, a, c}:
      Bool.and(sig.a(q, dt(g, bk, env, tys, l, a)), dt(g, bk, Con{E.var(l), env}, Con{a, tys}, 1n+l, E.clo(bk, c, E.var(l))))
    case 1n+g E.VRef{k, sp}:
      kind.data(E.force(bk, E.ty.app(bk, ref.ty(bk, E.df(bk, k)), List.reverse(&2, E.VArg, sp))))
    case 1n+g E.VVar{k, sp}:
      kind.data(E.force(bk, E.ty.app(bk, lvl.ty(env, tys, k), List.reverse(&2, E.VArg, sp))))
    case 1n+g o:
      False{}

def is.data(bk: E.BT, cx: Ctx, v: E.V) -> Bool:
  match cx:
    case Ctx{env, tys, l}:
      dt(1000n, bk, env, tys, l, v)

# a lambda's quantity against its type's: its own where both run or
# neither does, else the type's
def lam.q(+q: S.Q, +p: S.Q) -> S.Q:
  Bool.pick(S.Q, S.same(S.q.live(p), S.q.live(q)), q, p)

# a + lambda takes data only
def lam.ok(bk: E.BT, cx: Ctx, q: S.Q, p: S.Q, a: E.V) -> Bool:
  match q p:
    case S.Q2{} S.Q2{}:
      True{}
    case S.Q2{} o:
      is.data(bk, cx, a)
    case r o:
      True{}

def let.ok(bk: E.BT, cx: Ctx, q: S.Q, a: E.V) -> Bool:
  match q:
    case S.Q2{}:
      is.data(bk, cx, a)
    case o:
      True{}

def kind.of(q: S.Q) -> E.V:
  match q:
    case S.Q2{}:
      vt2()
    case o:
      vt1()

def kind.sig(q: S.Q, k: E.V) -> E.V:
  match q:
    case S.Q0{}:
      vt1()
    case S.Q1{}:
      E.VTyp{k}
    case S.Q2{}:
      vt2()

def lvl.env(+n: Nat) -> List<&2, E.V>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{E.var(p), lvl.env(p)}

def ok.if(c: Bool, t: S.Tm, ty: E.V, m: Nat) -> TR:
  match c:
    case True{}:
      TOk{t, ty}
    case False{}:
      TNo{m}

def ref.inf(bk: E.BT, k: Nat, d: Maybe<&2, S.Def>) -> TR:
  match d:
    case Some{S.Def{t, v}}:
      TOk{S.Ref{k}, E.eval(bk, Nil{}, t)}
    case None{}:
      TNo{3n}

def rw.fit(bk: E.BT, l: Nat, ex: Maybe<&2, E.V>, pb: E.V) -> Bool:
  match ex:
    case None{}:
      True{}
    case Some{t}:
      E.fits(bk, l, pb, t)

# The rules
# ---------

type TO is Data:
  TI{+cx: Ctx, +t: S.Tm}
  TC{+cx: Ctx, +t: S.Tm, +ty: E.V}
  TAn1{+cx: Ctx, +x: S.Tm, +r: TR}
  TAn2{+cx: Ctx, +x: S.Tm, +t: S.Tm, +tv: E.V}
  TAn3{+t: S.Tm, +tv: E.V, +r: TR}
  TAp1{+cx: Ctx, +x: S.Tm, +r: TR}
  TAp2{+cx: Ctx, +x: S.Tm, +f: S.Tm, +fty: E.V}
  TAp3{+cx: Ctx, +f: S.Tm, +p: S.Q, +c: E.Clo, +r: TR}
  TTy1{+r: TR}
  TMi1{+cx: Ctx, +b: S.Tm, +r: TR}
  TMi2{+a: S.Tm, +r: TR}
  TAl1{+cx: Ctx, +q: S.Q, +b: S.Tm, +r: TR}
  TAl2{+q: S.Q, +a: S.Tm, +r: TR}
  TEq1{+cx: Ctx, +a: S.Tm, +b: S.Tm, +r: TR}
  TEq2{+cx: Ctx, +a: S.Tm, +b: S.Tm, +t: S.Tm, +tv: E.V}
  TEq3{+cx: Ctx, +b: S.Tm, +t: S.Tm, +tv: E.V, +r: TR}
  TEq4{+a: S.Tm, +t: S.Tm, +r: TR}
  TTu1{+cx: Ctx, +b: S.Tm, +r: TR}
  TTu2{+a: S.Tm, +aty: E.V, +r: TR}
  TLe1{+cx: Ctx, +q: S.Q, +f: S.Tm, +ex: Maybe<&2, E.V>, +r: TR}
  TLe2{+c: Bool, +cx: Ctx, +q: S.Q, +f: S.Tm, +ex: Maybe<&2, E.V>, +v: S.Tm, +vty: E.V}
  TLe3{+q: S.Q, +v: S.Tm, +r: TR}
  TRw1{+cx: Ctx, +p: S.Tm, +f: S.Tm, +ex: Maybe<&2, E.V>, +r: TR}
  TRw2{+cx: Ctx, +p: S.Tm, +f: S.Tm, +ex: Maybe<&2, E.V>, +e: S.Tm, +ety: E.V}
  TRw3{+cx: Ctx, +f: S.Tm, +ex: Maybe<&2, E.V>, +e: S.Tm, +a: E.V, +b: E.V, +r: TR}
  TRw4{+cx: Ctx, +f: S.Tm, +ex: Maybe<&2, E.V>, +e: S.Tm, +a: E.V, +p: S.Tm, +pb: E.V}
  TRw5{+c: Bool, +pb: E.V, +e: S.Tm, +p: S.Tm, +r: TR}
  TLa1{+cx: Ctx, +q: S.Q, +f: S.Tm, +ty: E.V}
  TLa2{+c: Bool, +q: S.Q, +r: TR}
  TPr1{+cx: Ctx, +h: S.Tm, +ty: E.V}
  TPr2{+cx: Ctx, +h: S.Tm, +q: S.Q, +c: E.Clo, +s: E.V}
  TPr3{+c: Bool, +r: TR}
  TMa1{+cx: Ctx, +k: Nat, +h: S.Tm, +m: S.Tm, +ty: E.V}
  TMa2{+cx: Ctx, +k: Nat, +h: S.Tm, +m: S.Tm, +q: S.Q, +c: E.Clo, +e: E.V}
  TMa3{+ok: Bool, +cx: Ctx, +k: Nat, +m: S.Tm, +q: S.Q, +c: E.Clo, +ks: List<&2, Nat>, +r: TR}
  TMa4{+k: Nat, +h: S.Tm, +r: TR}
  TEf1{+ty: E.V}
  TEf2{+c: Bool, +e: E.V}
  TTc1{+cx: Ctx, +a: S.Tm, +b: S.Tm, +ty: E.V}
  TTc2{+cx: Ctx, +b: S.Tm, +q: S.Q, +c: E.Clo, +r: TR}
  TTc3{+q: S.Q, +a: S.Tm, +r: TR}
  TRf1{+l: Nat, +ty: E.V}
  TSg1{+cx: Ctx, +q: S.Q, +a: S.Tm, +b: S.Tm, +ty: E.V}
  TSg2{+cx: Ctx, +q: S.Q, +b: S.Tm, +k: E.V, +r: TR}
  TSg3{+q: S.Q, +a: S.Tm, +r: TR}
  TSp0{+c: Bool, +cx: Ctx, +t: S.Tm, +ty: E.V}
  TSp1{+cx: Ctx, +h: S.Tm, +ty: E.V, +xs: List<&2, S.Arg>, +mvs: List<&2, E.MV>, +as: List<&2, S.Arg>}
  TSp2{+v: E.V, +cx: Ctx, +h: S.Tm, +ty: E.V, +q: S.Q, +i: Nat, +xs: List<&2, S.Arg>, +mvs: List<&2, E.MV>, +as: List<&2, S.Arg>}
  TSp3{+cx: Ctx, +h: S.Tm, +ty: E.V, +q: S.Q, +xs: List<&2, S.Arg>, +mvs: List<&2, E.MV>, +as: List<&2, S.Arg>, +r: TR}
  TSp4{+as: List<&2, S.Arg>, +r: TR}
  TFb{+l: Nat, +ty: E.V, +r: TR}

def tc(+f: Nat, +bk: E.BT, op: TO) -> TR:
  match f op:
    case 0n o:
      TNo{0n}
    case 1n+g TI{cx, S.Var{i}}:
      TOk{S.Var{i}, E.env.at(ctx.tys(cx), i)}
    case 1n+g TI{cx, S.Ref{k}}:
      ref.inf(bk, k, E.df(bk, k))
    case 1n+g TI{cx, S.Ann{x, t}}:
      tc(g, bk, TAn1{cx, x, tc(g, bk, TC{cx, t, vt1()})})
    case 1n+g TAn1{cx, x, TOk{t, u}}:
      tc(g, bk, TAn2{cx, x, t, E.eval(bk, ctx.env(cx), t)})
    case 1n+g TAn2{cx, x, t, tv}:
      tc(g, bk, TAn3{t, tv, tc(g, bk, TC{cx, x, tv})})
    case 1n+g TAn3{t, tv, TOk{x, u}}:
      TOk{S.Ann{x, t}, tv}
    case 1n+g TI{cx, S.Ap{q, a, x}}:
      tc(g, bk, TAp1{cx, x, tc(g, bk, TI{cx, a})})
    case 1n+g TAp1{cx, x, TOk{a, aty}}:
      tc(g, bk, TAp2{cx, x, a, E.force(bk, aty)})
    case 1n+g TAp2{cx, x, a, E.VAll{p, d, c}}:
      tc(g, bk, TAp3{cx, a, p, c, tc(g, bk, TC{cx, x, d})})
    case 1n+g TAp3{cx, a, p, c, TOk{x, u}}:
      TOk{S.Ap{p, a, x}, E.clo(bk, c, E.eval(bk, ctx.env(cx), x))}
    case 1n+g TI{cx, S.Typ{q}}:
      tc(g, bk, TTy1{tc(g, bk, TC{cx, q, vq()})})
    case 1n+g TTy1{TOk{q, u}}:
      TOk{S.Typ{q}, vt1()}
    case 1n+g TI{cx, S.Min{a, b}}:
      tc(g, bk, TMi1{cx, b, tc(g, bk, TC{cx, a, vq()})})
    case 1n+g TMi1{cx, b, TOk{a, u}}:
      tc(g, bk, TMi2{a, tc(g, bk, TC{cx, b, vq()})})
    case 1n+g TMi2{a, TOk{b, u}}:
      TOk{S.Min{a, b}, vq()}
    case 1n+g TI{cx, S.All{q, a, b}}:
      tc(g, bk, TAl1{cx, q, b, tc(g, bk, TC{cx, a, kind.of(q)})})
    case 1n+g TAl1{cx, q, b, TOk{a, u}}:
      tc(g, bk, TAl2{q, a, tc(g, bk, TC{ctx.bind(cx, E.eval(bk, ctx.env(cx), a)), b, vt1()})})
    case 1n+g TAl2{q, a, TOk{b, u}}:
      TOk{S.All{q, a, b}, vt1()}
    case 1n+g TI{cx, S.Enu{ks}}:
      TOk{S.Enu{ks}, vt2()}
    case 1n+g TI{cx, S.Lab{k}}:
      TOk{S.Lab{k}, E.VEnu{[k]}}
    case 1n+g TI{cx, S.Eql{a, b, t}}:
      tc(g, bk, TEq1{cx, a, b, tc(g, bk, TC{cx, t, vt1()})})
    case 1n+g TEq1{cx, a, b, TOk{t, u}}:
      tc(g, bk, TEq2{cx, a, b, t, E.eval(bk, ctx.env(cx), t)})
    case 1n+g TEq2{cx, a, b, t, tv}:
      tc(g, bk, TEq3{cx, b, t, tv, tc(g, bk, TC{cx, a, tv})})
    case 1n+g TEq3{cx, b, t, tv, TOk{a, u}}:
      tc(g, bk, TEq4{a, t, tc(g, bk, TC{cx, b, tv})})
    case 1n+g TEq4{a, t, TOk{b, u}}:
      TOk{S.Eql{a, b, t}, vt2()}
    case 1n+g TI{cx, S.Tup{q, a, b}}:
      tc(g, bk, TTu1{cx, b, tc(g, bk, TI{cx, a})})
    case 1n+g TTu1{cx, b, TOk{a, aty}}:
      tc(g, bk, TTu2{a, aty, tc(g, bk, TI{cx, b})})
    case 1n+g TTu2{a, aty, TOk{b, bty}}:
      TOk{S.Tup{S.Q1{}, a, b}, E.VSig{S.Q1{}, aty, E.CConst{bty}}}
    case 1n+g TI{cx, S.Let{q, v, b}}:
      tc(g, bk, TLe1{cx, q, b, None{}, tc(g, bk, TI{cx, v})})
    case 1n+g TC{cx, S.Let{q, v, b}, ty}:
      tc(g, bk, TLe1{cx, q, b, Some{ty}, tc(g, bk, TI{cx, v})})
    case 1n+g TLe1{cx, q, b, ex, TOk{v, vty}}:
      tc(g, bk, TLe2{let.ok(bk, cx, q, vty), cx, q, b, ex, v, vty})
    case 1n+g TLe2{True{}, cx, q, b, None{}, v, vty}:
      tc(g, bk, TLe3{q, v, tc(g, bk, TI{ctx.let(cx, vty, E.eval(bk, ctx.env(cx), v)), b})})
    case 1n+g TLe2{True{}, cx, q, b, Some{ty}, v, vty}:
      tc(g, bk, TLe3{q, v, tc(g, bk, TC{ctx.let(cx, vty, E.eval(bk, ctx.env(cx), v)), b, ty})})
    case 1n+g TLe3{q, v, TOk{b, bty}}:
      TOk{S.Let{q, v, b}, bty}
    case 1n+g TI{cx, S.Rwt{e, p, b}}:
      tc(g, bk, TRw1{cx, p, b, None{}, tc(g, bk, TI{cx, e})})
    case 1n+g TC{cx, S.Rwt{e, p, b}, ty}:
      tc(g, bk, TRw1{cx, p, b, Some{ty}, tc(g, bk, TI{cx, e})})
    case 1n+g TRw1{cx, p, b, ex, TOk{e, ety}}:
      tc(g, bk, TRw2{cx, p, b, ex, e, E.force(bk, ety)})
    case 1n+g TRw2{cx, p, b, ex, e, E.VEql{x, y, t}}:
      tc(g, bk, TRw3{cx, b, ex, e, x, y, tc(g, bk, TC{ctx.bind(ctx.bind(cx, t), E.VEql{x, E.var(ctx.l(cx)), t}), p, vt1()})})
    case 1n+g TRw3{cx, b, ex, e, x, y, TOk{p, u}}:
      tc(g, bk, TRw4{cx, b, ex, e, x, p, E.eval(bk, Con{E.eval(bk, ctx.env(cx), e), Con{y, ctx.env(cx)}}, p)})
    case 1n+g TRw4{cx, b, ex, e, x, p, pb}:
      tc(g, bk, TRw5{rw.fit(bk, ctx.l(cx), ex, pb), pb, e, p, tc(g, bk, TC{cx, b, E.eval(bk, Con{E.VRfl{}, Con{x, ctx.env(cx)}}, p)})})
    case 1n+g TRw5{True{}, pb, e, p, TOk{b, u}}:
      TOk{S.Rwt{e, p, b}, pb}
    case 1n+g TI{cx, t}:
      TNo{1n}
    case 1n+g TC{cx, S.Lam{q, b}, ty}:
      tc(g, bk, TLa1{cx, q, b, E.force(bk, ty)})
    case 1n+g TLa1{cx, q, b, E.VAll{p, a, c}}:
      tc(g, bk, TLa2{lam.ok(bk, cx, lam.q(q, p), p, a), lam.q(q, p), tc(g, bk, TC{ctx.bind(cx, a), b, E.clo(bk, c, E.var(ctx.l(cx)))})})
    case 1n+g TLa2{True{}, q, TOk{b, u}}:
      TOk{S.Lam{q, b}, E.VRfl{}}
    case 1n+g TC{cx, S.Prj{h}, ty}:
      tc(g, bk, TPr1{cx, h, E.force(bk, ty)})
    case 1n+g TPr1{cx, h, E.VAll{q, s, c}}:
      tc(g, bk, TPr2{cx, h, q, c, E.force(bk, s)})
    case 1n+g TPr2{cx, h, q, c, E.VSig{r, a, cb}}:
      tc(g, bk, TPr3{S.q.live(q), tc(g, bk, TC{cx, h, E.VAll{S.q.fld(r, q), a, E.CPrjA{q, r, cb, c}}})})
    case 1n+g TPr3{True{}, TOk{h, u}}:
      TOk{S.Prj{h}, E.VRfl{}}
    case 1n+g TC{cx, S.Mat{k, h, m}, ty}:
      tc(g, bk, TMa1{cx, k, h, m, E.force(bk, ty)})
    case 1n+g TMa1{cx, k, h, m, E.VAll{q, e, c}}:
      tc(g, bk, TMa2{cx, k, h, m, q, c, E.force(bk, e)})
    case 1n+g TMa2{cx, k, h, m, q, c, E.VEnu{ks}}:
      tc(g, bk, TMa3{Bool.and(S.q.live(q), S.mem(ks, k)), cx, k, m, q, c, ks, tc(g, bk, TC{cx, h, E.clo(bk, c, E.VLab{k})})})
    case 1n+g TMa3{True{}, cx, k, m, q, c, ks, TOk{h, u}}:
      tc(g, bk, TMa4{k, h, tc(g, bk, TC{cx, m, E.VAll{q, E.VEnu{S.del(ks, k)}, c}})})
    case 1n+g TMa4{k, h, TOk{m, u}}:
      TOk{S.Mat{k, h, m}, E.VRfl{}}
    case 1n+g TC{cx, S.Efq{}, ty}:
      tc(g, bk, TEf1{E.force(bk, ty)})
    case 1n+g TEf1{E.VAll{q, e, c}}:
      tc(g, bk, TEf2{S.q.live(q), E.force(bk, e)})
    case 1n+g TEf2{True{}, E.VEnu{Nil{}}}:
      TOk{S.Efq{}, E.VRfl{}}
    case 1n+g TC{cx, S.Tup{q, a, b}, ty}:
      tc(g, bk, TTc1{cx, a, b, E.force(bk, ty)})
    case 1n+g TTc1{cx, a, b, E.VSig{r, t, c}}:
      tc(g, bk, TTc2{cx, b, r, c, tc(g, bk, TC{cx, a, t})})
    case 1n+g TTc2{cx, b, r, c, TOk{a, u}}:
      tc(g, bk, TTc3{r, a, tc(g, bk, TC{cx, b, E.clo(bk, c, E.eval(bk, ctx.env(cx), a))})})
    case 1n+g TTc3{r, a, TOk{b, u}}:
      TOk{S.Tup{r, a, b}, E.VRfl{}}
    case 1n+g TC{cx, S.Rfl{}, ty}:
      tc(g, bk, TRf1{ctx.l(cx), E.force(bk, ty)})
    case 1n+g TRf1{l, E.VEql{a, b, t}}:
      ok.if(E.conv(bk, l, a, b), S.Rfl{}, E.VRfl{}, 4n)
    case 1n+g TC{cx, S.Sig{q, a, b}, ty}:
      tc(g, bk, TSg1{cx, q, a, b, E.force(bk, ty)})
    case 1n+g TSg1{cx, q, a, b, E.VTyp{k}}:
      tc(g, bk, TSg2{cx, q, b, k, tc(g, bk, TC{cx, a, kind.sig(q, k)})})
    case 1n+g TSg2{cx, q, b, k, TOk{a, u}}:
      tc(g, bk, TSg3{q, a, tc(g, bk, TC{ctx.bind(cx, E.eval(bk, ctx.env(cx), a)), b, E.VTyp{k}})})
    case 1n+g TSg3{q, a, TOk{b, u}}:
      TOk{S.Sig{q, a, b}, E.VRfl{}}
    case 1n+g TC{cx, S.Ap{q, a, x}, ty}:
      tc(g, bk, TSp0{S.takes(S.head(a)), cx, S.Ap{q, a, x}, ty})
    case 1n+g TSp0{False{}, cx, t, ty}:
      tc(g, bk, TFb{ctx.l(cx), ty, tc(g, bk, TI{cx, t})})
    case 1n+g TSp0{True{}, cx, t, ty}:
      tc(g, bk, TSp1{cx, S.head(t), ty, S.args(t, Nil{}), Nil{}, Nil{}})
    case 1n+g TSp1{cx, h, ty, Con{S.Arg{q, S.Var{i}}, r}, mvs, as}:
      tc(g, bk, TSp2{E.env.at(ctx.env(cx), i), cx, h, ty, q, i, r, mvs, as})
    case 1n+g TSp2{E.VVar{lv, Nil{}}, cx, h, ty, q, i, r, mvs, as}:
      tc(g, bk, TSp1{cx, h, ty, r, Con{E.MDep{Nat.sub(Nat.sub(ctx.l(cx), 1n), lv), q, E.quote(bk, ctx.l(cx), E.env.at(ctx.tys(cx), i))}, mvs}, Con{S.Arg{q, S.Var{i}}, as}})
    case 1n+g TSp2{v, cx, h, ty, q, i, r, mvs, as}:
      tc(g, bk, TSp1{cx, h, ty, r, Con{E.MNon{q, E.env.at(ctx.tys(cx), i)}, mvs}, Con{S.Arg{q, S.Var{i}}, as}})
    case 1n+g TSp1{cx, h, ty, Con{S.Arg{q, x}, r}, mvs, as}:
      tc(g, bk, TSp3{cx, h, ty, q, r, mvs, as, tc(g, bk, TI{cx, x})})
    case 1n+g TSp3{cx, h, ty, q, r, mvs, as, TOk{x, xty}}:
      tc(g, bk, TSp1{cx, h, ty, r, Con{E.MNon{q, xty}, mvs}, Con{S.Arg{q, x}, as}})
    case 1n+g TSp1{cx, h, ty, Nil{}, mvs, as}:
      tc(g, bk, TSp4{List.reverse(&2, S.Arg, as), tc(g, bk, TC{cx, h, E.mot(bk, lvl.env(ctx.l(cx)), List.reverse(&2, E.MV, mvs), E.quote(bk, ctx.l(cx), ty))})})
    case 1n+g TSp4{as, TOk{h, u}}:
      TOk{S.spine(as, h), E.VRfl{}}
    case 1n+g TC{cx, t, ty}:
      tc(g, bk, TFb{ctx.l(cx), ty, tc(g, bk, TI{cx, t})})
    case 1n+g TFb{l, ty, TOk{t, u}}:
      ok.if(E.fits(bk, l, u, ty), t, E.VRfl{}, 2n)
    case 1n+g o:
      TNo{9n}

def fuel() -> Nat:
  1000000n

# t with its quantities set, if it has type ty in scope cx
def check(bk: E.BT, cx: Ctx, t: S.Tm, ty: E.V) -> TR:
  tc(fuel(), bk, TC{cx, t, ty})

# Books
# -----

type DR is Data:
  DOk{+d: S.Def}
  DNo{+m: Nat}

def cx0() -> Ctx:
  Ctx{Nil{}, Nil{}, 0n}

def def.c2(t: S.Tm, r: TR) -> DR:
  match r:
    case TOk{v, u}:
      DOk{S.Def{t, v}}
    case TNo{m}:
      DNo{m}

def def.c1(+bk: E.BT, v: S.Tm, r: TR) -> DR:
  match r:
    case TOk{+t, u}:
      def.c2(t, check(bk, cx0(), v, E.eval(bk, Nil{}, t)))
    case TNo{m}:
      DNo{Nat.add(100n, m)}

# a def with its quantities set, if its type is a type and its body has it
def def.chk(+bk: E.BT, d: S.Def) -> DR:
  match d:
    case S.Def{t, v}:
      def.c1(bk, v, check(bk, cx0(), t, vt1()))

def defs.chk(ds: List<&2, S.Def>, +bk: E.BT) -> List<&2, DR>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, r}:
      Con{def.chk(bk, d), defs.chk(r, bk)}

def book(+bk: S.Book) -> List<&2, DR>:
  defs.chk(bk, E.bt.of(bk))

# Term equality
# -------------

def tm.eq(a: S.Tm, b: S.Tm) -> Bool:
  match a b:
    case S.Var{i} S.Var{j}:
      Nat.is_eq(i, j)
    case S.Ref{i} S.Ref{j}:
      Nat.is_eq(i, j)
    case S.Ann{x, t} S.Ann{y, u}:
      Bool.and(tm.eq(x, y), tm.eq(t, u))
    case S.Let{q, v, f} S.Let{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(tm.eq(v, w), tm.eq(f, g)))
    case S.Typ{q} S.Typ{p}:
      tm.eq(q, p)
    case S.Min{x, t} S.Min{y, u}:
      Bool.and(tm.eq(x, y), tm.eq(t, u))
    case S.All{q, v, f} S.All{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(tm.eq(v, w), tm.eq(f, g)))
    case S.Lam{q, f} S.Lam{p, g}:
      Bool.and(S.q.eq(q, p), tm.eq(f, g))
    case S.Ap{q, v, f} S.Ap{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(tm.eq(v, w), tm.eq(f, g)))
    case S.Sig{q, v, f} S.Sig{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(tm.eq(v, w), tm.eq(f, g)))
    case S.Tup{q, v, f} S.Tup{p, w, g}:
      Bool.and(S.q.eq(q, p), Bool.and(tm.eq(v, w), tm.eq(f, g)))
    case S.Prj{f} S.Prj{g}:
      tm.eq(f, g)
    case S.Enu{ks} S.Enu{js}:
      E.nats.eq(ks, js)
    case S.Lab{i} S.Lab{j}:
      Nat.is_eq(i, j)
    case S.Mat{i, v, f} S.Mat{j, w, g}:
      Bool.and(Nat.is_eq(i, j), Bool.and(tm.eq(v, w), tm.eq(f, g)))
    case S.Efq{} S.Efq{}:
      True{}
    case S.Eql{x, v, f} S.Eql{y, w, g}:
      Bool.and(tm.eq(x, y), Bool.and(tm.eq(v, w), tm.eq(f, g)))
    case S.Rfl{} S.Rfl{}:
      True{}
    case S.Rwt{x, v, f} S.Rwt{y, w, g}:
      Bool.and(tm.eq(x, y), Bool.and(tm.eq(v, w), tm.eq(f, g)))
    case x y:
      False{}

def def.eq(a: S.Def, b: S.Def) -> Bool:
  match a b:
    case S.Def{t, v} S.Def{u, w}:
      Bool.and(tm.eq(t, u), tm.eq(v, w))

# every def named is in the book: no Ref at n or past it
def refs.ok(t: S.Tm, +n: Nat) -> Bool:
  match t:
    case S.Var{i}:
      True{}
    case S.Ref{k}:
      Nat.is_lt(k, n)
    case S.Ann{x, u}:
      Bool.and(refs.ok(x, n), refs.ok(u, n))
    case S.Let{q, v, f}:
      Bool.and(refs.ok(v, n), refs.ok(f, n))
    case S.Typ{q}:
      refs.ok(q, n)
    case S.Min{a, b}:
      Bool.and(refs.ok(a, n), refs.ok(b, n))
    case S.All{q, a, b}:
      Bool.and(refs.ok(a, n), refs.ok(b, n))
    case S.Lam{q, f}:
      refs.ok(f, n)
    case S.Ap{q, f, x}:
      Bool.and(refs.ok(f, n), refs.ok(x, n))
    case S.Sig{q, a, b}:
      Bool.and(refs.ok(a, n), refs.ok(b, n))
    case S.Tup{q, a, b}:
      Bool.and(refs.ok(a, n), refs.ok(b, n))
    case S.Prj{h}:
      refs.ok(h, n)
    case S.Enu{ks}:
      True{}
    case S.Lab{k}:
      True{}
    case S.Mat{k, h, m}:
      Bool.and(refs.ok(h, n), refs.ok(m, n))
    case S.Efq{}:
      True{}
    case S.Eql{a, b, u}:
      Bool.and(refs.ok(a, n), Bool.and(refs.ok(b, n), refs.ok(u, n)))
    case S.Rfl{}:
      True{}
    case S.Rwt{e, p, f}:
      Bool.and(refs.ok(e, n), Bool.and(refs.ok(p, n), refs.ok(f, n)))

def closed.go(ds: List<&2, S.Def>, +n: Nat) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{S.Def{t, v}, r}:
      Bool.and(refs.ok(t, n), Bool.and(refs.ok(v, n), closed.go(r, n)))

# a book names only what it defines
def closed(+bk: S.Book) -> Bool:
  closed.go(bk, List.length(&2, S.Def, bk))

# the book with the quantities the checker set, def by def
def fixed(rs: List<&2, DR>, ds: List<&2, S.Def>) -> List<&2, S.Def>:
  match rs ds:
    case Con{DOk{e}, rr} Con{d, dr}:
      Con{e, fixed(rr, dr)}
    case Con{DNo{m}, rr} Con{d, dr}:
      Con{d, fixed(rr, dr)}
    case a b:
      Nil{}

# every def checks as it stands: the checker has no quantity to set
def same(rs: List<&2, DR>, ds: List<&2, S.Def>) -> Bool:
  match rs ds:
    case Nil{} Nil{}:
      True{}
    case Con{DOk{e}, rr} Con{d, dr}:
      Bool.and(def.eq(e, d), same(rr, dr))
    case a b:
      False{}

def typed(+bk: S.Book) -> Bool:
  same(book(bk), bk)

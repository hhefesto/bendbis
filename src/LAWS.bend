import Base
import ./Core.bend as C
import ./Flat.bend as F
import ./High.bend as H
import ./Lex.bend as L
import ./Load.bend as Ld
import ./Text.bend as T
import ./PHelp.bend as X
import ./Parse.bend as Ps
import ./Res.bend as R
import ./ParseOld.bend as PO

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# LAWS: what bendbis's own functions satisfy, proven in Bend, each passing
# `bend src/LAWS.bend --verdict` (BendTT rechecks every proof). Below: the
# quantity algebra, spans, application spines (term_apply and
# term_unapply), and match flattening's pattern and row helpers. The first
# set is the quantity algebra the checker's usage rides on (Core's q.add,
# q.join, q.dem: bend.ts's quant_add, quant_join, quant_dem), the facts
# check-lam, check-let and uses_close lean on: - is the unit of both, +
# absorbs, both commute, join is idempotent, and dem keeps - and passes
# any other demand on.

# q.add (quant_add)
# -----------------

law q.add.none_l:
  for q: C.Q
  {C.q.add(C.QN{}, q) == q : C.Q}

def q.add.none_l(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

law q.add.none_r:
  for q: C.Q
  {C.q.add(q, C.QN{}) == q : C.Q}

def q.add.none_r(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

law q.add.comm:
  for a: C.Q
  for b: C.Q
  {C.q.add(a, b) == C.q.add(b, a) : C.Q}

def q.add.comm(a, b):
  match a b:
    case C.QN{} C.QN{}:
      {==}
    case C.QN{} C.QL{}:
      {==}
    case C.QN{} C.QM{}:
      {==}
    case C.QL{} C.QN{}:
      {==}
    case C.QL{} C.QL{}:
      {==}
    case C.QL{} C.QM{}:
      {==}
    case C.QM{} C.QN{}:
      {==}
    case C.QM{} C.QL{}:
      {==}
    case C.QM{} C.QM{}:
      {==}

# two live uses are many: what uses_close reports as "consumed more than once"
law q.add.lone_lone:
  {C.q.add(C.QL{}, C.QL{}) == C.QM{} : C.Q}

def q.add.lone_lone():
  {==}

# q.join (quant_join)
# -------------------

law q.join.none_l:
  for q: C.Q
  {C.q.join(C.QN{}, q) == q : C.Q}

def q.join.none_l(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

law q.join.many_l:
  for q: C.Q
  {C.q.join(C.QM{}, q) == C.QM{} : C.Q}

def q.join.many_l(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

law q.join.idem:
  for q: C.Q
  {C.q.join(q, q) == q : C.Q}

def q.join.idem(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

law q.join.comm:
  for a: C.Q
  for b: C.Q
  {C.q.join(a, b) == C.q.join(b, a) : C.Q}

def q.join.comm(a, b):
  match a b:
    case C.QN{} C.QN{}:
      {==}
    case C.QN{} C.QL{}:
      {==}
    case C.QN{} C.QM{}:
      {==}
    case C.QL{} C.QN{}:
      {==}
    case C.QL{} C.QL{}:
      {==}
    case C.QL{} C.QM{}:
      {==}
    case C.QM{} C.QN{}:
      {==}
    case C.QM{} C.QL{}:
      {==}
    case C.QM{} C.QM{}:
      {==}

# q.dem (quant_dem)
# -----------------

law q.dem.none:
  for qt: C.Q
  {C.q.dem(C.QN{}, qt) == C.QN{} : C.Q}

def q.dem.none(qt):
  {==}

law q.dem.lone:
  for qt: C.Q
  {C.q.dem(C.QL{}, qt) == qt : C.Q}

def q.dem.lone(qt):
  {==}

law q.dem.many:
  for qt: C.Q
  {C.q.dem(C.QM{}, qt) == qt : C.Q}

def q.dem.many(qt):
  {==}

# q.show (quant_show): the three spellings
law q.show.all:
  {[C.q.show(C.QN{}), C.q.show(C.QL{}), C.q.show(C.QM{})] == ["-", "", "+"] : List<&2, String>}

def q.show.all():
  {==}

# More of the algebra: both operations associate, + absorbs on either
# side, and the predicates read it
# ------------------------------------------------------------------

law q.add.assoc:
  for a: C.Q
  for b: C.Q
  for c: C.Q
  {C.q.add(C.q.add(a, b), c) == C.q.add(a, C.q.add(b, c)) : C.Q}

def q.add.assoc(a, b, c):
  match a b c:
    case C.QN{} C.QN{} C.QN{}:
      {==}
    case C.QN{} C.QN{} C.QL{}:
      {==}
    case C.QN{} C.QN{} C.QM{}:
      {==}
    case C.QN{} C.QL{} C.QN{}:
      {==}
    case C.QN{} C.QL{} C.QL{}:
      {==}
    case C.QN{} C.QL{} C.QM{}:
      {==}
    case C.QN{} C.QM{} C.QN{}:
      {==}
    case C.QN{} C.QM{} C.QL{}:
      {==}
    case C.QN{} C.QM{} C.QM{}:
      {==}
    case C.QL{} C.QN{} C.QN{}:
      {==}
    case C.QL{} C.QN{} C.QL{}:
      {==}
    case C.QL{} C.QN{} C.QM{}:
      {==}
    case C.QL{} C.QL{} C.QN{}:
      {==}
    case C.QL{} C.QL{} C.QL{}:
      {==}
    case C.QL{} C.QL{} C.QM{}:
      {==}
    case C.QL{} C.QM{} C.QN{}:
      {==}
    case C.QL{} C.QM{} C.QL{}:
      {==}
    case C.QL{} C.QM{} C.QM{}:
      {==}
    case C.QM{} C.QN{} C.QN{}:
      {==}
    case C.QM{} C.QN{} C.QL{}:
      {==}
    case C.QM{} C.QN{} C.QM{}:
      {==}
    case C.QM{} C.QL{} C.QN{}:
      {==}
    case C.QM{} C.QL{} C.QL{}:
      {==}
    case C.QM{} C.QL{} C.QM{}:
      {==}
    case C.QM{} C.QM{} C.QN{}:
      {==}
    case C.QM{} C.QM{} C.QL{}:
      {==}
    case C.QM{} C.QM{} C.QM{}:
      {==}

law q.join.assoc:
  for a: C.Q
  for b: C.Q
  for c: C.Q
  {C.q.join(C.q.join(a, b), c) == C.q.join(a, C.q.join(b, c)) : C.Q}

def q.join.assoc(a, b, c):
  match a b c:
    case C.QN{} C.QN{} C.QN{}:
      {==}
    case C.QN{} C.QN{} C.QL{}:
      {==}
    case C.QN{} C.QN{} C.QM{}:
      {==}
    case C.QN{} C.QL{} C.QN{}:
      {==}
    case C.QN{} C.QL{} C.QL{}:
      {==}
    case C.QN{} C.QL{} C.QM{}:
      {==}
    case C.QN{} C.QM{} C.QN{}:
      {==}
    case C.QN{} C.QM{} C.QL{}:
      {==}
    case C.QN{} C.QM{} C.QM{}:
      {==}
    case C.QL{} C.QN{} C.QN{}:
      {==}
    case C.QL{} C.QN{} C.QL{}:
      {==}
    case C.QL{} C.QN{} C.QM{}:
      {==}
    case C.QL{} C.QL{} C.QN{}:
      {==}
    case C.QL{} C.QL{} C.QL{}:
      {==}
    case C.QL{} C.QL{} C.QM{}:
      {==}
    case C.QL{} C.QM{} C.QN{}:
      {==}
    case C.QL{} C.QM{} C.QL{}:
      {==}
    case C.QL{} C.QM{} C.QM{}:
      {==}
    case C.QM{} C.QN{} C.QN{}:
      {==}
    case C.QM{} C.QN{} C.QL{}:
      {==}
    case C.QM{} C.QN{} C.QM{}:
      {==}
    case C.QM{} C.QL{} C.QN{}:
      {==}
    case C.QM{} C.QL{} C.QL{}:
      {==}
    case C.QM{} C.QL{} C.QM{}:
      {==}
    case C.QM{} C.QM{} C.QN{}:
      {==}
    case C.QM{} C.QM{} C.QL{}:
      {==}
    case C.QM{} C.QM{} C.QM{}:
      {==}

law q.add.many_l:
  for q: C.Q
  {C.q.add(C.QM{}, q) == C.QM{} : C.Q}

def q.add.many_l(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

law q.add.many_r:
  for q: C.Q
  {C.q.add(q, C.QM{}) == C.QM{} : C.Q}

def q.add.many_r(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

law q.join.none_r:
  for q: C.Q
  {C.q.join(q, C.QN{}) == q : C.Q}

def q.join.none_r(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

law q.join.many_r:
  for q: C.Q
  {C.q.join(q, C.QM{}) == C.QM{} : C.Q}

def q.join.many_r(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

# join is below add: in the order - < (live) < +, q.join(a, b) never
# exceeds q.add(a, b), so joining the two branches of a match never asks
# more than using both
law q.join.below_add:
  for a: C.Q
  for b: C.Q
  {C.q.join(C.q.add(a, b), C.q.join(a, b)) == C.q.add(a, b) : C.Q}

def q.join.below_add(a, b):
  match a b:
    case C.QN{} C.QN{}:
      {==}
    case C.QN{} C.QL{}:
      {==}
    case C.QN{} C.QM{}:
      {==}
    case C.QL{} C.QN{}:
      {==}
    case C.QL{} C.QL{}:
      {==}
    case C.QL{} C.QM{}:
      {==}
    case C.QM{} C.QN{}:
      {==}
    case C.QM{} C.QL{}:
      {==}
    case C.QM{} C.QM{}:
      {==}

# a demand of - is no demand, whatever the binder's quantity
law q.dem.none_r:
  for q: C.Q
  {C.q.dem(q, C.QN{}) == C.QN{} : C.Q}

def q.dem.none_r(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

# demanding twice is demanding once
law q.dem.idem:
  for q: C.Q
  for t: C.Q
  {C.q.dem(C.q.dem(q, t), t) == C.q.dem(q, t) : C.Q}

def q.dem.idem(q, t):
  match q t:
    case C.QN{} C.QN{}:
      {==}
    case C.QN{} C.QL{}:
      {==}
    case C.QN{} C.QM{}:
      {==}
    case C.QL{} C.QN{}:
      {==}
    case C.QL{} C.QL{}:
      {==}
    case C.QL{} C.QM{}:
      {==}
    case C.QM{} C.QN{}:
      {==}
    case C.QM{} C.QL{}:
      {==}
    case C.QM{} C.QM{}:
      {==}

# a sum is unused exactly when both parts are
law q.is_none.add:
  for a: C.Q
  for b: C.Q
  {C.q.is_none(C.q.add(a, b)) == Bool.and(C.q.is_none(a), C.q.is_none(b)) : Bool}

def q.is_none.add(a, b):
  match a b:
    case C.QN{} C.QN{}:
      {==}
    case C.QN{} C.QL{}:
      {==}
    case C.QN{} C.QM{}:
      {==}
    case C.QL{} C.QN{}:
      {==}
    case C.QL{} C.QL{}:
      {==}
    case C.QL{} C.QM{}:
      {==}
    case C.QM{} C.QN{}:
      {==}
    case C.QM{} C.QL{}:
      {==}
    case C.QM{} C.QM{}:
      {==}

# each quantity is exactly one of -, live and +
law q.is.one:
  for q: C.Q
  {Bool.or(C.q.is_none(q), Bool.or(C.q.is_lone(q), C.q.is_many(q))) == True{} : Bool}

def q.is.one(q):
  match q:
    case C.QN{}:
      {==}
    case C.QL{}:
      {==}
    case C.QM{}:
      {==}

# Spans (sp.or: the first span that is one)
# -----------------------------------------

law sp.or.none_l:
  for t: C.Sp
  {C.sp.or(C.NoSp{}, t) == t : C.Sp}

def sp.or.none_l(t):
  {==}

law sp.or.none_r:
  for s: C.Sp
  {C.sp.or(s, C.NoSp{}) == s : C.Sp}

def sp.or.none_r(s):
  match s:
    case C.NoSp{}:
      {==}
    case C.Sp{f, b, e}:
      {==}

law sp.or.assoc:
  for a: C.Sp
  for b: C.Sp
  for c: C.Sp
  {C.sp.or(C.sp.or(a, b), c) == C.sp.or(a, C.sp.or(b, c)) : C.Sp}

def sp.or.assoc(a, b, c):
  match a:
    case C.NoSp{}:
      {==}
    case C.Sp{f, x, e}:
      {==}

law sp.has.or:
  for s: C.Sp
  for t: C.Sp
  {C.sp.has(C.sp.or(s, t)) == Bool.or(C.sp.has(s), C.sp.has(t)) : Bool}

def sp.has.or(s, t):
  match s:
    case C.NoSp{}:
      {==}
    case C.Sp{f, b, e}:
      {==}

# Application spines (term_apply, term_unapply)
# ---------------------------------------------

# applying f to arguments keeps f's head
law tm.head.app:
  for xs: List<&2, C.Tm>
  for f: C.Tm
  for +s: C.Sp
  {C.tm.head(C.tm.app.go(xs, f, s)) == C.tm.head(f) : C.Tm}

def tm.head.app(xs, f, s):
  match xs:
    case Nil{}:
      {==}
    case Con{x, r}:
      tm.head.app(r, C.TApp{f, x, s}, s)

# splitting an applied term gives back its head and its arguments, those
# the spine had (acc) after the ones applied
law tm.unapp.app:
  for xs: List<&2, C.Tm>
  for f: C.Tm
  for +s: C.Sp
  for acc: List<&2, C.Tm>
  {C.tm.unapp.go(C.tm.app.go(xs, f, s), acc) == C.tm.unapp.go(f, List.append(&2, C.Tm, xs, acc)) : C.Tm & List<&2, C.Tm>}

def tm.unapp.app(xs, f, s, acc):
  match xs:
    case Nil{}:
      {==}
    case Con{x, r}:
      tm.unapp.app(r, C.TApp{f, x, s}, s, acc)

# term_unapply's head is tm.head's
law tm.unapp.head:
  for t: C.Tm
  for acc: List<&2, C.Tm>
  {Pair.fst(C.Tm, List<&2, C.Tm>, C.tm.unapp.go(t, acc)) == C.tm.head(t) : C.Tm}

def tm.unapp.head(t, acc):
  match t:
    case C.TApp{f, x, s}:
      tm.unapp.head(f, x <> acc)
    case C.TVar{k, i, s}:
      {==}
    case C.TVr{k, i, s, r}:
      {==}
    case C.TRef{k, s, b}:
      {==}
    case C.TSub{i, v, f, s}:
      {==}
    case C.TLet{bs, f, s}:
      {==}
    case C.TTyp{g, s}:
      {==}
    case C.TQnt{s}:
      {==}
    case C.TQua{q, s}:
      {==}
    case C.TMin{a, b, s}:
      {==}
    case C.TAll{q, k, i, A, B, s}:
      {==}
    case C.TLam{k, i, f, s, q}:
      {==}
    case C.TAdt{k, x, r, s}:
      {==}
    case C.TCtr{k, x, s}:
      {==}
    case C.TNat{v, s}:
      {==}
    case C.TU32{v, s}:
      {==}
    case C.TF32{v, s}:
      {==}
    case C.TStr{v, s}:
      {==}
    case C.TMat{k, h, m, s}:
      {==}
    case C.TEfq{s}:
      {==}
    case C.TEql{a, b, T, s}:
      {==}
    case C.TRfl{s}:
      {==}
    case C.TRwt{e, p, f, s}:
      {==}
    case C.THol{k, s}:
      {==}
    case C.TAnn{x, T, s}:
      {==}

# Match flattening (Flat)
# -----------------------

# setting a pattern's quantity to its own changes nothing
law pv.with_q.own:
  for +p: C.Pat
  {F.pv.with_q(p, F.pv.q(p)) == p : C.Pat}

def pv.with_q.own(p):
  match p:
    case C.PVar{k, i, q, s}:
      {==}
    case C.PCtr{k, xs, s}:
      {==}

# and a variable's quantity is the one set
law pv.q.with_q:
  for k: String
  for i: U32
  for o: C.Q
  for s: C.Sp
  for q: C.Q
  {F.pv.q(F.pv.with_q(C.PVar{k, i, o, s}, q)) == q : C.Q}

def pv.q.with_q(k, i, o, s, q):
  {==}

# dropping each row's first column keeps every row
law rows.tails.length:
  for rs: List<&2, C.Row>
  {List.length(&2, C.Row, F.rows.tails(rs)) == List.length(&2, C.Row, rs) : Nat}

def rows.tails.length(rs):
  match rs:
    case Nil{}:
      {==}
    case Con{C.Row{Con{p, ps}, f}, t}:
      %rows.tails.length(t) : {1n+List.length(&2, C.Row, F.rows.tails(t)) == 1n+_ : Nat}
      {==}
    case Con{C.Row{Nil{}, f}, t}:
      %rows.tails.length(t) : {1n+List.length(&2, C.Row, F.rows.tails(t)) == 1n+_ : Nat}
      {==}

# a pattern list read back as terms has one term a pattern
law patt.terms.length:
  for xs: List<&2, C.Pat>
  for +s: C.Sp
  {List.length(&2, C.Tm, F.patt.terms(xs, s)) == List.length(&2, C.Pat, xs) : Nat}

def patt.terms.length(xs, s):
  match xs:
    case Nil{}:
      {==}
    case Con{C.PVar{k, i, q, u}, t}:
      %patt.terms.length(t, s) : {1n+List.length(&2, C.Tm, F.patt.terms(t, s)) == 1n+_ : Nat}
      {==}
    case Con{C.PCtr{k, ys, u}, t}:
      %patt.terms.length(t, s) : {1n+List.length(&2, C.Tm, F.patt.terms(t, s)) == 1n+_ : Nat}
      {==}

# Dead Subs (Flat's sub.live): a Sub stays only over a term its index occurs
# in; a literal has none, so a Sub over one is the literal, and out of fuel
# the answer is yes (the Sub stays)
law tm.has.u32:
  for +i: U32
  for +n: U32
  for +s: C.Sp
  {C.tm.has(C.TU32{n, s}, i) == False{} : Bool}

def tm.has.u32(i, n, s):
  {==}

law sub.live.u32:
  for +i: U32
  for v: C.Pat
  for +n: U32
  for +s: C.Sp
  {F.sub.live(i, v, C.TU32{n, s}) == C.TU32{n, s} : C.Tm}

def sub.live.u32(i, v, n, s):
  {==}

law tms.has.out:
  for hit: Bool
  for ps: List<&2, C.Pat>
  for ts: List<&2, C.Tm>
  for +i: U32
  {C.tms.has(0n, hit, ps, ts, i) == True{} : Bool}

def tms.has.out(hit, ps, ts, i):
  match hit ps ts:
    case True{} Nil{} Nil{}:
      {==}
    case True{} Nil{} Con{t, r}:
      {==}
    case True{} Con{p, r} Nil{}:
      {==}
    case True{} Con{p, r} Con{t, u}:
      {==}
    case False{} Nil{} Nil{}:
      {==}
    case False{} Nil{} Con{t, r}:
      {==}
    case False{} Con{p, r} Nil{}:
      {==}
    case False{} Con{p, r} Con{t, u}:
      {==}

# The normal form in one walk (High.bend's nf): on a body with no bare
# operator, term_lower(term_higher(t)) read in one walk. Instances, one a
# kind of step: each side is computed (the machine is H.nf.slow at the
# empty environment and depth 0, P.norm's call), and they meet. The gates
# compare the two on every file's every def (DESIGN.md, "The gates")
law nf.u32:
  for +n: U32
  for +s: C.Sp
  {H.nf(C.TU32{n, s}) == H.nf.slow(C.TU32{n, s}, H.EmTip{}, 0) : H.HR}

def nf.u32(n, s):
  {==}

# a free name is a Ref at its span
law nf.free:
  for k: String
  for +s: C.Sp
  {H.nf(C.TVar{k, 5, s}) == H.nf.slow(C.TVar{k, 5, s}, H.EmTip{}, 0) : H.HR}

def nf.free(k, s):
  {==}

# a Lam's Var is Var(k, 0) under it, with the occurrence's span
law nf.lam:
  for +k: String
  for j: String
  for +f: U32
  for +b: U32
  for +e: U32
  for +s: C.Sp
  for q: C.Q
  {H.nf(C.TLam{k, 3, C.TVar{j, 3, C.Sp{f, b, e}}, s, q}) == H.nf.slow(C.TLam{k, 3, C.TVar{j, 3, C.Sp{f, b, e}}, s, q}, H.EmTip{}, 0) : H.HR}

def nf.lam(k, j, f, b, e, s, q):
  {==}

# a Sub's Var is its pattern, read where the Sub stands
law nf.sub:
  for x: String
  for h: String
  for +f: U32
  for +b: U32
  for +e: U32
  {H.nf(C.TSub{2, C.PCtr{"Con", [C.PVar{h, 7, C.QL{}, C.NoSp{}}], C.NoSp{}}, C.TVar{x, 2, C.Sp{f, b, e}}, C.NoSp{}}) == H.nf.slow(C.TSub{2, C.PCtr{"Con", [C.PVar{h, 7, C.QL{}, C.NoSp{}}], C.NoSp{}}, C.TVar{x, 2, C.Sp{f, b, e}}, C.NoSp{}}, H.EmTip{}, 0) : H.HR}

def nf.sub(x, h, f, b, e):
  {==}

# a Let's body sees its binding's Var at d
law nf.let:
  for +x: String
  for y: String
  for +n: U32
  for +f: U32
  for +b: U32
  for +e: U32
  {H.nf(C.TLet{[C.Bnd{x, 4, C.QL{}, C.TU32{n, C.NoSp{}}}], C.TVar{y, 4, C.Sp{f, b, e}}, C.NoSp{}}) == H.nf.slow(C.TLet{[C.Bnd{x, 4, C.QL{}, C.TU32{n, C.NoSp{}}}], C.TVar{y, 4, C.Sp{f, b, e}}, C.NoSp{}}, H.EmTip{}, 0) : H.HR}

def nf.let(x, y, n, f, b, e):
  {==}

# a Lam applied: the machine's beta step, as nf hands it over
law nf.beta:
  for +x: String
  for +n: U32
  for +f: U32
  for +b: U32
  for +e: U32
  for q: C.Q
  {H.nf(C.TApp{C.TLam{x, 1, C.TVar{x, 1, C.Sp{f, b, e}}, C.NoSp{}, q}, C.TU32{n, C.NoSp{}}, C.NoSp{}}) == H.nf.slow(C.TApp{C.TLam{x, 1, C.TVar{x, 1, C.Sp{f, b, e}}, C.NoSp{}, q}, C.TU32{n, C.NoSp{}}, C.NoSp{}}, H.EmTip{}, 0) : H.HR}

def nf.beta(x, n, f, b, e, q):
  {==}

# nf on its threaded environment (nu.go) against nf.go's persistent one
# (nf.old), where they could part: a Sub over a Lam's index, whose entry
# the Lam's is put back after (the second part reads the Lam's Var); a
# Sub's pattern read where the Sub stands, not under a later Sub of one
# of its variables (Var 3 is Con{Var 7, Var 8}, not Con{Var 7, Nil}); a
# Let's binding put back after its body (the second part's Var 4 is
# free). Each at the keys below 50 (nf.at, as the parser calls it) and
# below 0
law nf.nu.shadow:
  for +h: String
  for +x: String
  for +f: U32
  for +b: U32
  for +e: U32
  {H.nf.at(C.TLam{x, 3, C.TAnn{C.TSub{3, C.PCtr{"Con", [C.PVar{h, 7, C.QL{}, C.NoSp{}}], C.NoSp{}}, C.TVar{x, 3, C.Sp{f, b, e}}, C.NoSp{}}, C.TVar{x, 3, C.NoSp{}}, C.NoSp{}}, C.NoSp{}, C.QL{}}, 50) == H.nf.old(C.TLam{x, 3, C.TAnn{C.TSub{3, C.PCtr{"Con", [C.PVar{h, 7, C.QL{}, C.NoSp{}}], C.NoSp{}}, C.TVar{x, 3, C.Sp{f, b, e}}, C.NoSp{}}, C.TVar{x, 3, C.NoSp{}}, C.NoSp{}}, C.NoSp{}, C.QL{}}) : H.HR}

def nf.nu.shadow(h, x, f, b, e):
  {==}

law nf.nu.nested:
  for +h: String
  for +t: String
  for +x: String
  for +f: U32
  for +b: U32
  for +e: U32
  {H.nf.at(C.TLam{h, 7, C.TLam{t, 8, C.TSub{3, C.PCtr{"Con", [C.PVar{h, 7, C.QL{}, C.NoSp{}}, C.PVar{t, 8, C.QL{}, C.NoSp{}}], C.NoSp{}}, C.TSub{8, C.PCtr{"Nil", [], C.NoSp{}}, C.TVar{x, 3, C.Sp{f, b, e}}, C.NoSp{}}, C.NoSp{}}, C.NoSp{}, C.QL{}}, C.NoSp{}, C.QL{}}, 50) == H.nf.old(C.TLam{h, 7, C.TLam{t, 8, C.TSub{3, C.PCtr{"Con", [C.PVar{h, 7, C.QL{}, C.NoSp{}}, C.PVar{t, 8, C.QL{}, C.NoSp{}}], C.NoSp{}}, C.TSub{8, C.PCtr{"Nil", [], C.NoSp{}}, C.TVar{x, 3, C.Sp{f, b, e}}, C.NoSp{}}, C.NoSp{}}, C.NoSp{}, C.QL{}}, C.NoSp{}, C.QL{}}) : H.HR}

def nf.nu.nested(h, t, x, f, b, e):
  {==}

law nf.nu.let:
  for +x: String
  for +y: String
  for +n: U32
  for +f: U32
  for +b: U32
  for +e: U32
  {H.nf(C.TAnn{C.TLet{[C.Bnd{x, 4, C.QL{}, C.TU32{n, C.NoSp{}}}], C.TVar{y, 4, C.Sp{f, b, e}}, C.NoSp{}}, C.TVar{y, 4, C.NoSp{}}, C.NoSp{}}) == H.nf.old(C.TAnn{C.TLet{[C.Bnd{x, 4, C.QL{}, C.TU32{n, C.NoSp{}}}], C.TVar{y, 4, C.Sp{f, b, e}}, C.NoSp{}}, C.TVar{y, 4, C.NoSp{}}, C.NoSp{}}) : H.HR}

def nf.nu.let(x, y, n, f, b, e):
  {==}

# neighbouring indices keep their own entries (nu.key one to one)
law nf.nu.keys:
  for +x: String
  for +y: String
  for +f: U32
  for +b: U32
  for +e: U32
  {H.nf.at(C.TLam{x, 6, C.TLam{y, 7, C.TAnn{C.TVar{x, 6, C.Sp{f, b, e}}, C.TVar{y, 7, C.NoSp{}}, C.NoSp{}}, C.NoSp{}, C.QL{}}, C.NoSp{}, C.QL{}}, 50) == H.nf.old(C.TLam{x, 6, C.TLam{y, 7, C.TAnn{C.TVar{x, 6, C.Sp{f, b, e}}, C.TVar{y, 7, C.NoSp{}}, C.NoSp{}}, C.NoSp{}, C.QL{}}, C.NoSp{}, C.QL{}}) : H.HR}

def nf.nu.keys(x, y, f, b, e):
  {==}

# an entry set before the environment grows is read after it (index 150's
# key, 49, is in the first 64 cells; index 3's, 196, is past them)
law nf.nu.grow:
  for +x: String
  for +y: String
  for +f: U32
  for +b: U32
  for +e: U32
  {H.nf.at(C.TLam{x, 150, C.TLam{y, 3, C.TAnn{C.TVar{x, 150, C.Sp{f, b, e}}, C.TVar{y, 3, C.NoSp{}}, C.NoSp{}}, C.NoSp{}, C.QL{}}, C.NoSp{}, C.QL{}}, 200) == H.nf.old(C.TLam{x, 150, C.TLam{y, 3, C.TAnn{C.TVar{x, 150, C.Sp{f, b, e}}, C.TVar{y, 3, C.NoSp{}}, C.NoSp{}}, C.NoSp{}, C.QL{}}, C.NoSp{}, C.QL{}}) : H.HR}

def nf.nu.grow(x, y, f, b, e):
  {==}

# The lexer's steps (Lex.bend's P.eat.go, P.at_word.go, P.word.go and
# P.name.go: the state passed by hand, no closure applied) against their
# do-block forms in the parser's monad (P.eat.old, P.at_word.old,
# P.word.old, P.name.old, run on the same state): the same answer and the
# same state after, or the same error. Instances, one where each could
# part: blanks and a comment skipped first, a hit, a miss, half a token,
# the end of the input, a name unit after a word, a keyword (its error's
# span), no name at all, a name with a bad dot. The cursor's position,
# column, newline flag and previous unit are any, and so is the rest of
# the state (the file's text, its tables, the scope)
def lx.st(s: String, pos: U32, col: U32, nl: Bool, prev: U32, e: L.Env) -> L.St:
  L.St{L.Cur{T.units(s), pos, col, nl, prev}, e}

law lex.eat.hit:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.eat.go(":", lx.st("  :x", pos, col, nl, prev, e)) == L.P.eat.old(":")(lx.st("  :x", pos, col, nl, prev, e)) : L.R<Unit>}

def lex.eat.hit(pos, col, nl, prev, e):
  {==}

law lex.eat.comment:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.eat.go("->", lx.st(" # a -> b\n\t->T", pos, col, nl, prev, e)) == L.P.eat.old("->")(lx.st(" # a -> b\n\t->T", pos, col, nl, prev, e)) : L.R<Unit>}

def lex.eat.comment(pos, col, nl, prev, e):
  {==}

law lex.eat.miss:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.eat.go(":", lx.st(" x:", pos, col, nl, prev, e)) == L.P.eat.old(":")(lx.st(" x:", pos, col, nl, prev, e)) : L.R<Unit>}

def lex.eat.miss(pos, col, nl, prev, e):
  {==}

law lex.eat.half:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.eat.go("->", lx.st("-x", pos, col, nl, prev, e)) == L.P.eat.old("->")(lx.st("-x", pos, col, nl, prev, e)) : L.R<Unit>}

def lex.eat.half(pos, col, nl, prev, e):
  {==}

law lex.eat.end:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.eat.go(")", lx.st("  ", pos, col, nl, prev, e)) == L.P.eat.old(")")(lx.st("  ", pos, col, nl, prev, e)) : L.R<Unit>}

def lex.eat.end(pos, col, nl, prev, e):
  {==}

law lex.at_word.hit:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.at_word.go("case", lx.st("\n  case x", pos, col, nl, prev, e)) == L.P.at_word.old("case")(lx.st("\n  case x", pos, col, nl, prev, e)) : L.R<Bool>}

def lex.at_word.hit(pos, col, nl, prev, e):
  {==}

law lex.at_word.longer:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.at_word.go("case", lx.st(" case.x", pos, col, nl, prev, e)) == L.P.at_word.old("case")(lx.st(" case.x", pos, col, nl, prev, e)) : L.R<Bool>}

def lex.at_word.longer(pos, col, nl, prev, e):
  {==}

law lex.at_word.miss:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.at_word.go("case", lx.st("cat", pos, col, nl, prev, e)) == L.P.at_word.old("case")(lx.st("cat", pos, col, nl, prev, e)) : L.R<Bool>}

def lex.at_word.miss(pos, col, nl, prev, e):
  {==}

law lex.at_word.end:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.at_word.go("is", lx.st(" is", pos, col, nl, prev, e)) == L.P.at_word.old("is")(lx.st(" is", pos, col, nl, prev, e)) : L.R<Bool>}

def lex.at_word.end(pos, col, nl, prev, e):
  {==}

law lex.word.hit:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.word.go("return", lx.st("  return(x)", pos, col, nl, prev, e)) == L.P.word.old("return")(lx.st("  return(x)", pos, col, nl, prev, e)) : L.R<Bool>}

def lex.word.hit(pos, col, nl, prev, e):
  {==}

law lex.word.longer:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.word.go("is", lx.st(" is_x", pos, col, nl, prev, e)) == L.P.word.old("is")(lx.st(" is_x", pos, col, nl, prev, e)) : L.R<Bool>}

def lex.word.longer(pos, col, nl, prev, e):
  {==}

law lex.word.miss:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.word.go("def", lx.st(" # def\n de f", pos, col, nl, prev, e)) == L.P.word.old("def")(lx.st(" # def\n de f", pos, col, nl, prev, e)) : L.R<Bool>}

def lex.word.miss(pos, col, nl, prev, e):
  {==}

law lex.word.end:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.word.go("for", lx.st("for", pos, col, nl, prev, e)) == L.P.word.old("for")(lx.st("for", pos, col, nl, prev, e)) : L.R<Bool>}

def lex.word.end(pos, col, nl, prev, e):
  {==}

law lex.name.plain:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.name.go(lx.st(" \n Nat.add(x)", pos, col, nl, prev, e)) == L.P.name.old()(lx.st(" \n Nat.add(x)", pos, col, nl, prev, e)) : L.R<String>}

def lex.name.plain(pos, col, nl, prev, e):
  {==}

law lex.name.kw:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.name.go(lx.st("  match x", pos, col, nl, prev, e)) == L.P.name.old()(lx.st("  match x", pos, col, nl, prev, e)) : L.R<String>}

def lex.name.kw(pos, col, nl, prev, e):
  {==}

law lex.name.kw_at:
  for +e: L.Env
  {L.P.name.go(lx.st(" is", 7, 3, False{}, 32, e)) == L.P.name.old()(lx.st(" is", 7, 3, False{}, 32, e)) : L.R<String>}

def lex.name.kw_at(e):
  {==}

law lex.name.longer:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.name.go(lx.st("matches ", pos, col, nl, prev, e)) == L.P.name.old()(lx.st("matches ", pos, col, nl, prev, e)) : L.R<String>}

def lex.name.longer(pos, col, nl, prev, e):
  {==}

law lex.name.none:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.name.go(lx.st(" (x)", pos, col, nl, prev, e)) == L.P.name.old()(lx.st(" (x)", pos, col, nl, prev, e)) : L.R<String>}

def lex.name.none(pos, col, nl, prev, e):
  {==}

law lex.name.dot:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {L.P.name.go(lx.st(" a..b", pos, col, nl, prev, e)) == L.P.name.old()(lx.st(" a..b", pos, col, nl, prev, e)) : L.R<String>}

def lex.name.dot(pos, col, nl, prev, e):
  {==}

# Book reads (Core's mp.find, read by Map.bit): the value Base's Map.get
# answers, without its copy of the path. Instances small enough for
# BendTT's fuel: a node at a character's bits ("b", "c"), one at a
# length ("a", "ab": the second character's presence bit), each key's
# hit, the misses that reach a leaf, and the empty map
def mp.bc() -> Map<&2, U32>:
  Map.set(&2, U32, Map.set(&2, U32, Map.new(&2, U32), "b", 3), "c", 4)

def mp.aab() -> Map<&2, U32>:
  Map.set(&2, U32, Map.set(&2, U32, Map.new(&2, U32), "a", 1), "ab", 2)

def mp.of(m: Map<&2, U32>, k: String) -> U32:
  Pair.snd(Map<&2, U32>, U32, Map.get(U32, 0, m, k))

law mp.find.chr_lo:
  {C.mp.get(U32, 0, mp.bc(), "b") == mp.of(mp.bc(), "b") : U32}

def mp.find.chr_lo():
  {==}

law mp.find.chr_hi:
  {C.mp.get(U32, 0, mp.bc(), "c") == mp.of(mp.bc(), "c") : U32}

def mp.find.chr_hi():
  {==}

law mp.find.chr_miss:
  {C.mp.has(U32, mp.bc(), "d") == False{} : Bool}

def mp.find.chr_miss():
  {==}

law mp.find.len_short:
  {C.mp.get(U32, 0, mp.aab(), "a") == mp.of(mp.aab(), "a") : U32}

def mp.find.len_short():
  {==}

law mp.find.len_long:
  {C.mp.get(U32, 0, mp.aab(), "ab") == mp.of(mp.aab(), "ab") : U32}

def mp.find.len_long():
  {==}

law mp.find.len_miss:
  {C.mp.has(U32, mp.aab(), "aa") == False{} : Bool}

def mp.find.len_miss():
  {==}

law mp.find.empty:
  {C.mp.find(U32, Map.new(&2, U32), "ab") == None{} : Maybe<&2, U32>}

def mp.find.empty():
  {==}

# out of fuel, the walk reads on without it (mp.side, mp.walk): the same
# answers at fuel 0, on a node's either side and on a node below
law mp.go.spent_lo:
  {C.mp.go(U32, 0n, Map.bit("b", 32n), MLeaf{"b", 3}, MLeaf{"c", 4}) == Some{3} : Maybe<&2, U32>}

def mp.go.spent_lo():
  {==}

law mp.go.spent_hi:
  {C.mp.go(U32, 0n, Map.bit("ab", 33n), MLeaf{"a", 1}, MLeaf{"ab", 2}) == Some{2} : Maybe<&2, U32>}

def mp.go.spent_hi():
  {==}

law mp.go.spent_node:
  {C.mp.go(U32, 0n, Map.bit("c", 0n), MTip{}, mp.bc()) == Some{4} : Maybe<&2, U32>}

def mp.go.spent_node():
  {==}

# The lent reads (Core's mp.mem and mp.num: the walk only matches the map,
# so a caller's map is lent): Base's Map.has and Map.get answers, on the
# instances above, hits and misses, and the empty map
def mp.in(m: Map<&2, U32>, k: String) -> Bool:
  Pair.snd(Map<&2, U32>, Bool, Map.has(&2, U32, m, k))

law mp.mem.chr_lo:
  {C.mp.mem(U32, mp.bc(), "b") == mp.in(mp.bc(), "b") : Bool}

def mp.mem.chr_lo():
  {==}

law mp.mem.chr_hi:
  {C.mp.mem(U32, mp.bc(), "c") == mp.in(mp.bc(), "c") : Bool}

def mp.mem.chr_hi():
  {==}

law mp.mem.chr_miss:
  {C.mp.mem(U32, mp.bc(), "d") == mp.in(mp.bc(), "d") : Bool}

def mp.mem.chr_miss():
  {==}

law mp.mem.len_short:
  {C.mp.mem(U32, mp.aab(), "a") == mp.in(mp.aab(), "a") : Bool}

def mp.mem.len_short():
  {==}

law mp.mem.len_long:
  {C.mp.mem(U32, mp.aab(), "ab") == mp.in(mp.aab(), "ab") : Bool}

def mp.mem.len_long():
  {==}

law mp.mem.len_miss:
  {C.mp.mem(U32, mp.aab(), "aa") == mp.in(mp.aab(), "aa") : Bool}

def mp.mem.len_miss():
  {==}

law mp.mem.empty:
  {C.mp.mem(U32, Map.new(&2, U32), "ab") == False{} : Bool}

def mp.mem.empty():
  {==}

law mp.num.chr_lo:
  {C.mp.num(0, mp.bc(), "b") == mp.of(mp.bc(), "b") : U32}

def mp.num.chr_lo():
  {==}

law mp.num.chr_hi:
  {C.mp.num(0, mp.bc(), "c") == mp.of(mp.bc(), "c") : U32}

def mp.num.chr_hi():
  {==}

law mp.num.chr_miss:
  {C.mp.num(7, mp.bc(), "d") == 7 : U32}

def mp.num.chr_miss():
  {==}

law mp.num.len_short:
  {C.mp.num(0, mp.aab(), "a") == mp.of(mp.aab(), "a") : U32}

def mp.num.len_short():
  {==}

law mp.num.len_long:
  {C.mp.num(0, mp.aab(), "ab") == mp.of(mp.aab(), "ab") : U32}

def mp.num.len_long():
  {==}

law mp.num.len_miss:
  {C.mp.num(7, mp.aab(), "aa") == 7 : U32}

def mp.num.len_miss():
  {==}

law mp.num.empty:
  {C.mp.num(7, Map.new(&2, U32), "ab") == 7 : U32}

def mp.num.empty():
  {==}

# The lent compare (Core's nm.eq, a def whose strings are only matched, so
# the compiler lends them: no count on a shared name's cells) is Base's
# String.eq: the walk on the verdict so far is String.eq.go's at either
# verdict, and the walk from True is String.eq
law nm.eq.go.base:
  for a: String
  for b: String
  for s: Bool
  {C.nm.eq.go(a, b, s) == String.eq.go(a, b, s) : Bool}

def nm.eq.go.base(a, b, s):
  match a b s:
    case SNil{} SNil{} False{}:
      {==}
    case SNil{} SNil{} True{}:
      {==}
    case SNil{} SCon{h, t} False{}:
      {==}
    case SNil{} SCon{h, t} True{}:
      {==}
    case SCon{h, t} SNil{} False{}:
      {==}
    case SCon{h, t} SNil{} True{}:
      {==}
    case SCon{h1, t1} SCon{h2, t2} False{}:
      {==}
    case SCon{h1, t1} SCon{h2, t2} True{}:
      nm.eq.go.base(t1, t2, Char.is_eq(h1, h2))

law nm.eq.base:
  for a: String
  for b: String
  {C.nm.eq(a, b) == String.eq(a, b) : Bool}

def nm.eq.base(a, b):
  nm.eq.go.base(a, b, True{})

# the book's leaf read: mp.hit on a verdict is the Bool.pick it replaced,
# so mp.leaf answers what it answered with String.eq
law mp.hit.pick:
  for b: Bool
  for v: U32
  for key: String
  for k: String
  {C.mp.hit(U32, b, v, key, k) == Bool.pick(Maybe<&2, U32>, b, Some{v}, None{}) : Maybe<&2, U32>}

def mp.hit.pick(b, v, key, k):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law mp.leaf.base:
  for v: U32
  for +key: String
  for +k: String
  {C.mp.leaf(U32, v, key, k) == Bool.pick(Maybe<&2, U32>, String.eq(key, k), Some{v}, None{}) : Maybe<&2, U32>}

def mp.leaf.base(v, key, k):
  %nm.eq.base(key, k) : {C.mp.leaf(U32, v, key, k) == Bool.pick(Maybe<&2, U32>, _, Some{v}, None{}) : Maybe<&2, U32>}
  mp.hit.pick(C.nm.eq(key, k), v, key, k)

# Load's header, a line at a time (line.next, join.on): join.on(ls, rest)
# is join.lines with rest one more line, so the text the parser reads (the
# header's lines, blanked or kept, joined onto the text from the line that
# ends the header) is what join.lines made of line.split's lines; the
# ld.cut.* instances state that on texts, line.split and join.lines being
# inverse there
law ld.join.on:
  for ls: List<&2, List<&2, U32>>
  for rest: List<&2, U32>
  {Ld.join.on(ls, rest) == Ld.join.lines(List.append(&2, List<&2, U32>, ls, [rest])) : List<&2, U32>}

def ld.join.on(ls, rest):
  match ls:
    case Nil{}:
      {==}
    case Con{l, Nil{}}:
      {==}
    case Con{l, Con{a, u}}:
      %ld.join.on(Con{a, u}, rest) : {List.append(&2, U32, l, 10 <> Ld.join.on(Con{a, u}, rest)) == List.append(&2, U32, l, 10 <> _) : List<&2, U32>}
      {==}

def ld.from() -> List<&2, U32>:
  T.units("def x() -> U32:\n  1\n\n# end\n")

law ld.cut.none:
  {Ld.join.on(Nil{}, ld.from()) == Ld.join.lines(Ld.line.split(ld.from(), Nil{}, Nil{})) : List<&2, U32>}

def ld.cut.none():
  {==}

law ld.cut.two:
  {Ld.join.on([Nil{}, T.units("# a")], ld.from()) == Ld.join.lines(List.append(&2, List<&2, U32>, [Nil{}, T.units("# a")], Ld.line.split(ld.from(), Nil{}, Nil{}))) : List<&2, U32>}

def ld.cut.two():
  {==}

law ld.cut.empty:
  {Ld.join.on(Nil{}, Nil{}) == Ld.join.lines(Ld.line.split(Nil{}, Nil{}, Nil{})) : List<&2, U32>}

def ld.cut.empty():
  {==}

# line.next cuts the first of line.split's lines, the rest after its \n
law ld.next.first:
  {Ld.line.next(ld.from(), Nil{}) == Ld.Ln{T.units("def x() -> U32:"), Some{T.units("  1\n\n# end\n")}} : Ld.Ln}

def ld.next.first():
  {==}

law ld.next.last:
  {Ld.line.next(T.units("# end"), Nil{}) == Ld.Ln{T.units("# end"), None{}} : Ld.Ln}

def ld.next.last():
  {==}

# Load's parallel parse (load.par): a level's parses run over a balanced
# tree of parallel lets (jt.up of jt.ones), and jr.list reads the answers
# back. The tree's leaves, left to right (jt.flat), are the level's jobs
# in book order (jt.ones, jt.pair, jt.chain and jt.up keep them), and
# jr.list of jt.run is each job's parse in that order (jbs.run): so the
# answers merge (mg.go) in the order the jobs had, whatever runs first
def jt.flat(t: Ld.Jt, acc: List<&2, Ld.Jb>) -> List<&2, Ld.Jb>:
  match t:
    case Ld.JtNil{}:
      acc
    case Ld.JtOne{j}:
      j <> acc
    case Ld.JtTwo{l, r}:
      jt.flat(l, jt.flat(r, acc))

def jts.flat(ts: List<&2, Ld.Jt>, acc: List<&2, Ld.Jb>) -> List<&2, Ld.Jb>:
  match ts:
    case Nil{}:
      acc
    case Con{t, u}:
      jt.flat(t, jts.flat(u, acc))

# each job's parse, as jt.run's leaf runs it, in the jobs' order
def jbs.run(js: List<&2, Ld.Jb>, +bk: L.Bk, acc: List<&2, Ld.Jo>) -> List<&2, Ld.Jo>:
  match js:
    case Nil{}:
      acc
    case Con{Ld.Jb{n, +on, +f}, t}:
      Ld.jo.of(Ld.fr.path(f), Ld.jb.parse(f, on, bk)) <> jbs.run(t, bk, acc)

law jt.append.nil:
  for xs: List<&2, Ld.Jb>
  {List.append(&2, Ld.Jb, xs, Nil{}) == xs : List<&2, Ld.Jb>}

def jt.append.nil(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      %jt.append.nil(t) : {x <> List.append(&2, Ld.Jb, t, Nil{}) == x <> _ : List<&2, Ld.Jb>}
      {==}

law jt.ones.flat:
  for xs: List<&2, Ld.Jb>
  for acc: List<&2, Ld.Jb>
  {jts.flat(Ld.jt.ones(xs), acc) == List.append(&2, Ld.Jb, xs, acc) : List<&2, Ld.Jb>}

def jt.ones.flat(xs, acc):
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      %jt.ones.flat(t, acc) : {x <> jts.flat(Ld.jt.ones(t), acc) == x <> _ : List<&2, Ld.Jb>}
      {==}

law jt.pair.flat:
  for ts: List<&2, Ld.Jt>
  for acc: List<&2, Ld.Jb>
  {jts.flat(Ld.jt.pair(ts), acc) == jts.flat(ts, acc) : List<&2, Ld.Jb>}

def jt.pair.flat(ts, acc):
  match ts:
    case Nil{}:
      {==}
    case Con{a, Nil{}}:
      {==}
    case Con{a, Con{b, t}}:
      %jt.pair.flat(t, acc) : {jt.flat(a, jt.flat(b, jts.flat(Ld.jt.pair(t), acc))) == jt.flat(a, jt.flat(b, _)) : List<&2, Ld.Jb>}
      {==}

law jt.chain.flat:
  for ts: List<&2, Ld.Jt>
  for acc: List<&2, Ld.Jb>
  {jt.flat(Ld.jt.chain(ts), acc) == jts.flat(ts, acc) : List<&2, Ld.Jb>}

def jt.chain.flat(ts, acc):
  match ts:
    case Nil{}:
      {==}
    case Con{a, t}:
      %jt.chain.flat(t, acc) : {jt.flat(a, jt.flat(Ld.jt.chain(t), acc)) == jt.flat(a, _) : List<&2, Ld.Jb>}
      {==}

law jt.up.flat:
  for +fuel: Nat
  for ts: List<&2, Ld.Jt>
  for +acc: List<&2, Ld.Jb>
  {jt.flat(Ld.jt.up(fuel, ts), acc) == jts.flat(ts, acc) : List<&2, Ld.Jb>}

def jt.up.flat(fuel, ts, acc):
  match fuel ts:
    case _ Nil{}:
      {==}
    case _ Con{a, Nil{}}:
      {==}
    case 0n Con{a, Con{b, t}}:
      jt.chain.flat(Con{a, Con{b, t}}, acc)
    case 1n+f Con{+a, Con{+b, +t}}:
      %jt.pair.flat(Con{a, Con{b, t}}, acc) : {jt.flat(Ld.jt.up(f, Ld.jt.pair(Con{a, Con{b, t}})), acc) == _ : List<&2, Ld.Jb>}
      jt.up.flat(f, Ld.jt.pair(Con{a, Con{b, t}}), acc)

law jt.run.list:
  for t: Ld.Jt
  for +bk: L.Bk
  for +js: List<&2, Ld.Jb>
  for +acc: List<&2, Ld.Jo>
  {jbs.run(jt.flat(t, js), bk, acc) == Ld.jr.list(Ld.jt.run(t, bk), jbs.run(js, bk, acc)) : List<&2, Ld.Jo>}

def jt.run.list(t, bk, js, acc):
  match t:
    case Ld.JtNil{}:
      {==}
    case Ld.JtOne{j}:
      match j:
        case Ld.Jb{n, on, f}:
          {==}
    case Ld.JtTwo{+l, +r}:
      %jt.run.list(r, bk, js, acc) : {jbs.run(jt.flat(l, jt.flat(r, js)), bk, acc) == Ld.jr.list(Ld.jt.run(l, bk), _) : List<&2, Ld.Jo>}
      jt.run.list(l, bk, jt.flat(r, js), acc)

# a level as mg.level runs it: the parses in the level's order
law jt.level.order:
  for +fuel: Nat
  for +js: List<&2, Ld.Jb>
  for +bk: L.Bk
  {jbs.run(js, bk, Nil{}) == Ld.jr.list(Ld.jt.run(Ld.jt.up(fuel, Ld.jt.ones(js)), bk), Nil{}) : List<&2, Ld.Jo>}

def jt.level.order(fuel, js, bk):
  %jt.append.nil(js) : {jbs.run(_, bk, Nil{}) == Ld.jr.list(Ld.jt.run(Ld.jt.up(fuel, Ld.jt.ones(js)), bk), Nil{}) : List<&2, Ld.Jo>}
  %jt.ones.flat(js, Nil{}) : {jbs.run(_, bk, Nil{}) == Ld.jr.list(Ld.jt.run(Ld.jt.up(fuel, Ld.jt.ones(js)), bk), Nil{}) : List<&2, Ld.Jo>}
  %jt.up.flat(fuel, Ld.jt.ones(js), Nil{}) : {jbs.run(_, bk, Nil{}) == Ld.jr.list(Ld.jt.run(Ld.jt.up(fuel, Ld.jt.ones(js)), bk), Nil{}) : List<&2, Ld.Jo>}
  jt.run.list(Ld.jt.up(fuel, Ld.jt.ones(js)), bk, Nil{}, Nil{})

# The string and character literals' reads as steps on the state (PHelp's
# str.st, Parse's str.lit.q.go and chr.lit.go: no bind, no closure
# applied) against their do-block forms (X.str.go, ParseOld's str.lit.q,
# Parse's chr.lit), run on the same state: the same answer and state, or
# the same error. Instances, one where each could part: plain units to the
# quote, the empty string, the escapes (\n, \", \\), a \u{..} escape, a
# bad escape, a surrogate pair, no closing quote, the loop's fuel spent;
# a character, an escaped one, no closing ', the end of the input
law str.st.plain:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {X.str.st(8n, Nil{}, lx.st("ab\" x", pos, col, nl, prev, e)) == X.str.go(8n, Nil{})(lx.st("ab\" x", pos, col, nl, prev, e)) : L.R<List<&2, U32>>}

def str.st.plain(pos, col, nl, prev, e):
  {==}

law str.st.empty:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {X.str.st(8n, Nil{}, lx.st("\" x", pos, col, nl, prev, e)) == X.str.go(8n, Nil{})(lx.st("\" x", pos, col, nl, prev, e)) : L.R<List<&2, U32>>}

def str.st.empty(pos, col, nl, prev, e):
  {==}

law str.st.esc:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {X.str.st(8n, Nil{}, lx.st("a\\n\\\"\\\\b\" x", pos, col, nl, prev, e)) == X.str.go(8n, Nil{})(lx.st("a\\n\\\"\\\\b\" x", pos, col, nl, prev, e)) : L.R<List<&2, U32>>}

def str.st.esc(pos, col, nl, prev, e):
  {==}

law str.st.hex:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {X.str.st(8n, Nil{}, lx.st("\\u{41}z\"", pos, col, nl, prev, e)) == X.str.go(8n, Nil{})(lx.st("\\u{41}z\"", pos, col, nl, prev, e)) : L.R<List<&2, U32>>}

def str.st.hex(pos, col, nl, prev, e):
  {==}

law str.st.bad:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {X.str.st(8n, Nil{}, lx.st("a\\qb\"", pos, col, nl, prev, e)) == X.str.go(8n, Nil{})(lx.st("a\\qb\"", pos, col, nl, prev, e)) : L.R<List<&2, U32>>}

def str.st.bad(pos, col, nl, prev, e):
  {==}

law str.st.pair:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {X.str.st(8n, Nil{}, lx.st("\u{1F600}\"", pos, col, nl, prev, e)) == X.str.go(8n, Nil{})(lx.st("\u{1F600}\"", pos, col, nl, prev, e)) : L.R<List<&2, U32>>}

def str.st.pair(pos, col, nl, prev, e):
  {==}

law str.st.open:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {X.str.st(8n, Nil{}, lx.st("ab", pos, col, nl, prev, e)) == X.str.go(8n, Nil{})(lx.st("ab", pos, col, nl, prev, e)) : L.R<List<&2, U32>>}

def str.st.open(pos, col, nl, prev, e):
  {==}

law str.st.fuel:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +e: L.Env
  {X.str.st(2n, Nil{}, lx.st("abcd\"", pos, col, nl, prev, e)) == X.str.go(2n, Nil{})(lx.st("abcd\"", pos, col, nl, prev, e)) : L.R<List<&2, U32>>}

def str.st.fuel(pos, col, nl, prev, e):
  {==}

# the state of an instance whose steps read the Env's fields (a span's
# file id): an Env built of its eleven fields, each any
def lx.ste(s: String, pos: U32, col: U32, nl: Bool, prev: U32, e: L.Env) -> L.St:
  L.St{L.Cur{T.units(s), pos, col, nl, prev}, e}

law str.lit.q:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.str.lit.q.go(8n, pos, lx.ste("\"a\\tb\" + 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == PO.str.lit.q(8n, pos)(lx.ste("\"a\\tb\" + 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def str.lit.q(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law str.lit.q.open:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.str.lit.q.go(8n, pos, lx.ste("\"ab", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == PO.str.lit.q(8n, pos)(lx.ste("\"ab", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def str.lit.q.open(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law chr.lit.plain:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.chr.lit.go(pos, lx.ste("'a' x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == Ps.chr.lit(pos)(lx.ste("'a' x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def chr.lit.plain(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law chr.lit.esc:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.chr.lit.go(pos, lx.ste("'\\n'", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == Ps.chr.lit(pos)(lx.ste("'\\n'", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def chr.lit.esc(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law chr.lit.open:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.chr.lit.go(pos, lx.ste("'ab'", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == Ps.chr.lit(pos)(lx.ste("'ab'", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def chr.lit.open(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law chr.lit.end:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.chr.lit.go(pos, lx.ste("'", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == Ps.chr.lit(pos)(lx.ste("'", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def chr.lit.end(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}


# The telescope's reads as steps on the state (Parse's tele.head.st,
# tele.cell.st and tele.cell.i; Res's P.quant.go) against the do-blocks
# they replace (PjTele's and PjTeleCell's statements before and after the
# cell's type, as they were, below; P.quant), run on the same state: the
# same answer and state, or the same error. Instances: the close; a ~
# cell first, and after a plain one (refused); each quantity (- + none)
# under each close; a typed cell, a bare one, a missing colon, a
# duplicate field, a keyword for a name; a cell's end with its comma and
# without, with and without its ~ and bareness

# PjTele's statements up to its cell (Parse at 55b2d0d)
def tele.head.old(+close: U32, +tk: U32, +te: List<&2, X.Te>) -> L.P(X.PV):
  do L.P<X.PV>:
    L.P.skip()
    z : Bool <- L.P.take([close])
    X.ps.if(z, L.P.pure(X.PV, X.PvTe{List.reverse(&2, X.Te, te), tk}),
      st => (do L.P<X.PV>:
        tl : Bool <- L.P.at([126])
        Ps.tele.tilde(Bool.and(Bool.and(U32.is_eq(close, 41), tl), U32.is_lt(tk, X.tele.len(te))))
        +ct : Bool <- Ps.tele.ct(U32.is_eq(close, 41))
        q : C.Q <- Ps.tele.q(ct)
        return X.PvCq{ct, q})(st))

# PjTeleCell's statements before its type
def tele.cell.old(+close: U32, +te: List<&2, X.Te>, +q: C.Q) -> L.P(X.PV):
  do L.P<X.PV>:
    +beg : U32 <- L.P.pos()
    +k : String <- L.P.name()
    Ps.tele.dup(Bool.and(U32.is_eq(close, 125), X.tele.has(te, k)), k)
    +s : C.Sp <- R.P.span(beg)
    L.P.skip()
    colon : Bool <- L.P.at([58])
    +bare : Bool = Bool.and(C.q.is_lone(q), Bool.not(colon))
    Ps.tele.colon(bare)
    return X.PvCell{k, s, bare}

# PjTeleCell's statements after its type, the next PjTele's cells
def tele.cell.i.old(+ct: Bool, +tk: U32, te: List<&2, X.Te>, q: C.Q, +k: String, s: C.Sp, +bare: Bool, T: C.Tm) -> L.P(X.PV):
  do L.P<X.PV>:
    i : U32 <- R.P.open(k)
    L.P.skip()
    _ : Bool <- L.P.take([44])
    return X.PvTe{X.Te{Bool.pick(C.Q, bare, C.QN{}, q), k, i, T, s} <> te, Bool.pick(U32, ct, (tk + 1 : U32), tk)}

def te1() -> List<&2, X.Te>:
  [X.Te{C.QL{}, "x", 0, C.TEfq{C.NoSp{}}, C.NoSp{}}]

law tele.head.close:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.head.st(41, 0, Nil{}, lx.ste(" ) -> T", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.head.old(41, 0, Nil{})(lx.ste(" ) -> T", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.head.close(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.head.tilde:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.head.st(41, 0, Nil{}, lx.ste("~n: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.head.old(41, 0, Nil{})(lx.ste("~n: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.head.tilde(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.head.tilde.late:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.head.st(41, 0, te1(), lx.ste("~n: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.head.old(41, 0, te1())(lx.ste("~n: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.head.tilde.late(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.head.plus:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.head.st(41, 1, te1(), lx.ste(" +x: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.head.old(41, 1, te1())(lx.ste(" +x: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.head.plus(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.head.minus:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.head.st(125, 0, Nil{}, lx.ste("-x: U32}", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.head.old(125, 0, Nil{})(lx.ste("-x: U32}", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.head.minus(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.head.none:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.head.st(62, 0, Nil{}, lx.ste("x: Type>", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.head.old(62, 0, Nil{})(lx.ste("x: Type>", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.head.none(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.cell.typed:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.cell.st(41, Nil{}, C.QL{}, lx.ste("xs : List<U32>)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.cell.old(41, Nil{}, C.QL{})(lx.ste("xs : List<U32>)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.cell.typed(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.cell.bare:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.cell.st(125, te1(), C.QL{}, lx.ste("y, z}", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.cell.old(125, te1(), C.QL{})(lx.ste("y, z}", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.cell.bare(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.cell.nocolon:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.cell.st(41, Nil{}, C.QN{}, lx.ste("y U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.cell.old(41, Nil{}, C.QN{})(lx.ste("y U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.cell.nocolon(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.cell.dup:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.cell.st(125, te1(), C.QL{}, lx.ste("x: U32}", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.cell.old(125, te1(), C.QL{})(lx.ste("x: U32}", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.cell.dup(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.cell.kw:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.cell.st(41, Nil{}, C.QL{}, lx.ste("match: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.cell.old(41, Nil{}, C.QL{})(lx.ste("match: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.cell.kw(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.cell.i.comma:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.cell.i(True{}, 0, te1(), C.QM{}, "y", C.NoSp{}, False{}, C.TEfq{C.NoSp{}}, R.P.open.go("y", lx.ste(" , z: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}))) == tele.cell.i.old(True{}, 0, te1(), C.QM{}, "y", C.NoSp{}, False{}, C.TEfq{C.NoSp{}})(lx.ste(" , z: U32)", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.cell.i.comma(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.cell.i.end:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.cell.i(False{}, 2, Nil{}, C.QM{}, "_", C.NoSp{}, True{}, C.TQnt{C.NoSp{}}, R.P.open.go("_", lx.ste(")", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}))) == tele.cell.i.old(False{}, 2, Nil{}, C.QM{}, "_", C.NoSp{}, True{}, C.TQnt{C.NoSp{}})(lx.ste(")", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.cell.i.end(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law quant.none:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {R.P.quant.go(lx.ste(" x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == R.P.quant()(lx.ste(" x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<C.Q>}

def quant.none(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law quant.minus:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {R.P.quant.go(lx.ste(" -x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == R.P.quant()(lx.ste(" -x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<C.Q>}

def quant.minus(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law quant.plus:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {R.P.quant.go(lx.ste("+ x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == R.P.quant()(lx.ste("+ x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<C.Q>}

def quant.plus(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

def te2() -> List<&2, X.Te>:
  [X.Te{C.QL{}, "b", 1, C.TEfq{C.NoSp{}}, C.NoSp{}}, X.Te{C.QM{}, "a", 0, C.TQnt{C.NoSp{}}, C.NoSp{}}]

law tele.head.close2:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.head.st(41, 1, te2(), lx.ste(")", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.head.old(41, 1, te2())(lx.ste(")", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.head.close2(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law tele.head.tilde.brace:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.tele.head.st(125, 0, Nil{}, lx.ste("~x: U32}", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == tele.head.old(125, 0, Nil{})(lx.ste("~x: U32}", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def tele.head.tilde.brace(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}


# A body's and a match's rows' reads as steps on the state (Parse's
# body.head.st, rows.cond.st, rows.end.sp, row.head.st, row.qs.st,
# st.close) against the do-blocks they replace (PjBody's, PjRows' and
# PjRow's statements as they were, below; Parse's rows.cond; R.P.close),
# run on the same state: the same answer and state, or the same error.
# Instances: a match, a let, a word that only begins with match, the end
# of the input; a row at the case column, another statement, a case column
# not right of the body's, a word that only begins with case; the rows'
# end (two rows: the order); a row's head with its case and without; its
# patterns as many as the scrutinees and not; the scope closed

# PjBody's statements before its match or let (Parse at a36d1ff)
def body.head.old() -> L.P(X.PV):
  do L.P<X.PV>:
    +beg : U32 <- L.P.skip_pos()
    +bcol : U32 <- L.P.col()
    m : Bool <- L.P.word("match")
    return X.PvBh{beg, bcol, m}

# PjRows' end
def rows.end.old(es: List<&2, C.Tm>, acc: List<&2, C.Row>, +beg: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    s : C.Sp <- R.P.span(beg)
    return X.PvB{C.BMat{es, List.reverse(&2, C.Row, acc), s}}

# PjRow's statements before its patterns' terms
def row.head.old() -> L.P(X.PV):
  do L.P<X.PV>:
    +rcol : U32 <- L.P.col()
    _ : Bool <- L.P.word("case")
    +qbeg : U32 <- L.P.skip_pos()
    return X.PvRh{rcol, qbeg}

# PjRow's choice after its patterns' terms: the depth when as many as the
# scrutinees (else rows.count.fail's, PjRowFail, as before)
def row.qs.old(+n: U32, +qs: List<&2, C.Tm>) -> L.P(X.PV):
  X.ps.if(U32.is_eq(X.tms.len(qs), n),
    (do L.P<X.PV>:
      +n0 : U32 <- R.P.depth()
      return X.PvQs{qs, n0}),
    L.P.pure(X.PV, X.PvTs{qs}))

def rows2() -> List<&2, C.Row>:
  [C.Row{Nil{}, C.BTm{C.TVar{"a", 0, C.NoSp{}}}}, C.Row{Nil{}, C.BTm{C.TVar{"b", 0, C.NoSp{}}}}]

def tms1() -> List<&2, C.Tm>:
  [C.TVar{"x", 0, C.NoSp{}}]

law body.head.match:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.body.head.st(lx.ste("  match x:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == body.head.old()(lx.ste("  match x:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def body.head.match(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law body.head.let:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.body.head.st(lx.ste("  y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == body.head.old()(lx.ste("  y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def body.head.let(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law body.head.word:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.body.head.st(lx.ste(" matchy = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == body.head.old()(lx.ste(" matchy = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def body.head.word(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law body.head.end:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.body.head.st(lx.ste("", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == body.head.old()(lx.ste("", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def body.head.end(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law rows.cond.case:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.rows.cond.st(U32.is_gt(4, 0), 4, lx.ste("  case 1:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == Ps.rows.cond(0, 4)(lx.ste("  case 1:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<Bool>}

def rows.cond.case(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law rows.cond.other:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.rows.cond.st(U32.is_gt(4, 0), 4, lx.ste("  y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == Ps.rows.cond(0, 4)(lx.ste("  y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<Bool>}

def rows.cond.other(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law rows.cond.out:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.rows.cond.st(U32.is_gt(4, 4), 4, lx.ste("case 1:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == Ps.rows.cond(4, 4)(lx.ste("case 1:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<Bool>}

def rows.cond.out(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law rows.cond.word:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.rows.cond.st(U32.is_gt(4, 0), 4, lx.ste("  cases", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == Ps.rows.cond(0, 4)(lx.ste("  cases", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<Bool>}

def rows.cond.word(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law rows.end:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.rows.end.sp(Nil{}, rows2(), R.P.span.go(3, lx.ste(" x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}))) == rows.end.old(Nil{}, rows2(), 3)(lx.ste(" x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def rows.end(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law row.head.case:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.row.head.st(lx.ste("case  0n:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == row.head.old()(lx.ste("case  0n:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def row.head.case(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law row.head.nocase:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.row.head.st(lx.ste("cas x:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == row.head.old()(lx.ste("cas x:", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def row.head.nocase(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law row.qs.eq:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.row.qs.st(U32.is_eq(X.tms.len(tms1()), 1), tms1(), lx.ste("x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == row.qs.old(1, tms1())(lx.ste("x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def row.qs.eq(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law row.qs.ne:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.row.qs.st(U32.is_eq(X.tms.len(tms1()), 2), tms1(), lx.ste("x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == row.qs.old(2, tms1())(lx.ste("x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def row.qs.ne(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law close.st:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {L.ROk{Unit{}, Ps.st.close(1, lx.ste("x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}))} == R.P.close(1)(lx.ste("x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<Unit>}

def close.st(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}


# A let's reads as steps on the state (Parse's local.neg.st,
# local.more.at, local.t.st, local.tt.st, local.u.st, local.w.st,
# local.let.st, local.typed.sp, local.v.end.st) against the do-blocks they
# replace (PjLocal's, PjLocalTs', PjLocalT's, PjLocalU's, PjLocalW's and
# PjLocalV's statements as they were, below; Parse's local.more,
# local.plus, local.typed, local.write.more), run on the same state: the
# same answer and state, or the same error. Instances: a -name, a keyword
# there; another binder, a newline, a +, a keyword; a typed let, two
# binders before a colon, no colon; after a type an =, none (the cursor,
# holes and annotations put back); a let, an ==, no =, two binders, a
# type; a write with more after it, at the end, not a write; a + where no
# = may follow it, one where it may; a typed value; the let's end with a ;
# and without

# PjLocal's - branch before its binders (Parse at a36d1ff)
def local.neg.old(+beg: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    k : String <- L.P.name()
    s : C.Sp <- R.P.span(beg)
    return X.PvT{C.TVar{k, 0, s}}

# PjLocalTs' read, `z : Bool <- local.more(q)`, and as ps.go reads it
def local.more.old(+q: C.Q) -> L.P(X.PV):
  do L.P<X.PV>:
    z : Bool <- Ps.local.more(q)
    return X.PvZ{z}

def local.more.new(+q: C.Q, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{+c, e}:
      L.ROk{X.PvZ{Ps.local.more.at(q, c)}, L.St{c, e}}

# PjLocalT's reads before its choice
def local.t.old(+n: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    +at : U32 <- L.P.pos()
    +hs : U32 <- R.P.hols()
    +c0 : L.Cur <- L.P.cur()
    colon : Bool <- L.P.at([58])
    seen : Bool <- R.P.ann_has(at)
    return X.PvLt{at, hs, c0, Bool.and(Bool.and(U32.is_eq(n, 1), colon), Bool.not(seen))}

# PjLocalT's typed branch after its type
def local.tt.old(T: C.Tm, +at: U32, +hs: U32, c0: L.Cur) -> L.P(X.PV):
  do L.P<X.PV>:
    L.P.skip()
    eq : Bool <- L.P.at([61])
    X.ps.if(eq, L.P.pure(X.PV, X.PvMt{Some{T}}),
      st2 => (do L.P<X.PV>:
        R.P.ann_add(at)
        L.P.set_cur(c0)
        R.P.set_hols(hs)
        return X.PvMt{None{}})(st2))

# PjLocalU's reads and its choice
def local.u.old(+q: C.Q, +ts: List<&2, C.Tm>, +T: Maybe<&2, C.Tm>) -> L.P(X.PV):
  do L.P<X.PV>:
    +eq : Bool <- L.P.at([61])
    +eqeq : Bool <- L.P.at([61, 61])
    return X.PvZ2{Bool.and(Bool.and(Bool.not(Ps.maybe.is(T)), C.q.is_lone(q)), Bool.and(U32.is_eq(X.tms.len(ts), 1), Bool.not(Bool.and(eq, Bool.not(eqeq))))), Bool.or(Bool.not(eq), eqeq)}

# PjLocalU's statement with no =, and PjLocalW's choice
def lw.pick(w: Maybe<&2, C.Tm>, more: Bool) -> Maybe<&2, C.Tm>:
  match w more:
    case Some{v} True{}:
      Some{v}
    case _ _:
      None{}

def local.w.old(+t: C.Tm, +beg: U32, +bcol: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    +w : Maybe<&2, C.Tm> <- X.P.term_write(t, beg)
    more : Bool <- Ps.local.write.more(Ps.maybe.is(w), bcol)
    return X.PvMt{lw.pick(w, more)}

# PjLocalU's let before its values
def local.let.old(ts: List<&2, C.Tm>, z: Bool) -> L.P(X.PV):
  do L.P<X.PV>:
    e : L.Env <- L.P.env()
    Ps.local.plus(X.plus.first(L.env.txt(e), List.drop(&2, C.Tm, ts, 1n)), z)
    L.P.eat("=")
    return X.PvU{}

# local.typed's end
def local.typed.old(v: C.Tm, A: C.Tm, +beg: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    s : C.Sp <- R.P.span(beg)
    return X.PvTs{[C.TAnn{v, A, s}]}

# PjLocalV's end before its patterns
def local.v.end.old() -> L.P(X.PV):
  do L.P<X.PV>:
    L.P.skip()
    _ : Bool <- L.P.take([59])
    +n0 : U32 <- R.P.depth()
    return X.PvN{n0}

def lv(k: String, +b: U32) -> C.Tm:
  C.TVar{k, 0, C.Sp{0, b, (b + 1 : U32)}}

# a[i] <- v at 3: Array.set's application to the array, a at 3, i, v
def lw.set() -> C.Tm:
  C.TApp{C.TApp{C.TApp{C.TApp{C.TRef{"Array.set", C.NoSp{}, False{}}, lv("A", 0), C.NoSp{}}, lv("a", 3), C.NoSp{}}, lv("i", 5), C.NoSp{}}, lv("v", 7), C.NoSp{}}

def lc0() -> L.Cur:
  L.Cur{T.units(": T"), 2, 3, False{}, 32}

law local.neg:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.neg.st(1, lx.ste("xs = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.neg.old(1)(lx.ste("xs = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.neg(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.neg.kw:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.neg.st(1, lx.ste("match = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.neg.old(1)(lx.ste("match = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.neg.kw(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.more.name:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {local.more.new(C.QL{}, lx.ste("y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.more.old(C.QL{})(lx.ste("y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.more.name(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.more.nl:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {local.more.new(C.QL{}, lx.ste("= 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.more.old(C.QL{})(lx.ste("= 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.more.nl(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.more.plus:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {local.more.new(C.QL{}, lx.ste("+y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.more.old(C.QL{})(lx.ste("+y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.more.plus(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.more.plusn:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {local.more.new(C.QN{}, lx.ste("+y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.more.old(C.QN{})(lx.ste("+y = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.more.plusn(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.more.kw:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {local.more.new(C.QL{}, lx.ste("with x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.more.old(C.QL{})(lx.ste("with x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.more.kw(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.t.typed:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.t.st(1, lx.ste(": U32 = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.t.old(1)(lx.ste(": U32 = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.t.typed(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.t.two:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.t.st(2, lx.ste(": U32 = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.t.old(2)(lx.ste(": U32 = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.t.two(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.t.none:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.t.st(1, lx.ste("= 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.t.old(1)(lx.ste("= 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.t.none(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.tt.eq:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.tt.st(lv("U32", 1), 5, 7, lc0(), lx.ste("  = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.tt.old(lv("U32", 1), 5, 7, lc0())(lx.ste("  = 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.tt.eq(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.tt.back:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.tt.st(lv("U32", 1), 5, 7, lc0(), lx.ste("  x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.tt.old(lv("U32", 1), 5, 7, lc0())(lx.ste("  x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.tt.back(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.u.let:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.u.st(C.QL{}, [lv("x", 0)], None{}, lx.ste("= 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.u.old(C.QL{}, [lv("x", 0)], None{})(lx.ste("= 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.u.let(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.u.eqeq:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.u.st(C.QL{}, [lv("x", 0)], None{}, lx.ste("== 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.u.old(C.QL{}, [lv("x", 0)], None{})(lx.ste("== 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.u.eqeq(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.u.term:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.u.st(C.QL{}, [lv("x", 0)], None{}, lx.ste("", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.u.old(C.QL{}, [lv("x", 0)], None{})(lx.ste("", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.u.term(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.u.two:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.u.st(C.QL{}, [lv("x", 0), lv("y", 2)], None{}, lx.ste("= 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.u.old(C.QL{}, [lv("x", 0), lv("y", 2)], None{})(lx.ste("= 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.u.two(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.u.typed:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.u.st(C.QL{}, [lv("x", 0)], Some{lv("U32", 4)}, lx.ste("x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.u.old(C.QL{}, [lv("x", 0)], Some{lv("U32", 4)})(lx.ste("x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.u.typed(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.u.neg:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.u.st(C.QN{}, [lv("x", 0)], None{}, lx.ste("", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.u.old(C.QN{}, [lv("x", 0)], None{})(lx.ste("", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.u.neg(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.w.more:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +ds: List<&2, C.Dcl>
  {Ps.local.w.st(lw.set(), 3, 2, lx.ste("; y", pos, col, nl, prev, L.Env{txt, fid, "", al, dir, frs, sc, dep, ann, L.bk.nil(), ds})) == local.w.old(lw.set(), 3, 2)(lx.ste("; y", pos, col, nl, prev, L.Env{txt, fid, "", al, dir, frs, sc, dep, ann, L.bk.nil(), ds})) : L.R<X.PV>}

def local.w.more(pos, col, nl, prev, txt, fid, al, dir, frs, sc, dep, ann, ds):
  {==}

law local.w.end:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +ds: List<&2, C.Dcl>
  {Ps.local.w.st(lw.set(), 3, 2, lx.ste("", pos, col, nl, prev, L.Env{txt, fid, "", al, dir, frs, sc, dep, ann, L.bk.nil(), ds})) == local.w.old(lw.set(), 3, 2)(lx.ste("", pos, col, nl, prev, L.Env{txt, fid, "", al, dir, frs, sc, dep, ann, L.bk.nil(), ds})) : L.R<X.PV>}

def local.w.end(pos, col, nl, prev, txt, fid, al, dir, frs, sc, dep, ann, ds):
  {==}

law local.w.other:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +ds: List<&2, C.Dcl>
  {Ps.local.w.st(lw.set(), 4, 2, lx.ste("; y", pos, col, nl, prev, L.Env{txt, fid, "", al, dir, frs, sc, dep, ann, L.bk.nil(), ds})) == local.w.old(lw.set(), 4, 2)(lx.ste("; y", pos, col, nl, prev, L.Env{txt, fid, "", al, dir, frs, sc, dep, ann, L.bk.nil(), ds})) : L.R<X.PV>}

def local.w.other(pos, col, nl, prev, txt, fid, al, dir, frs, sc, dep, ann, ds):
  {==}

law local.w.term:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.w.st(lv("x", 3), 3, 2, lx.ste("; y", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.w.old(lv("x", 3), 3, 2)(lx.ste("; y", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.w.term(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.let:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.let.st([lv("x", 0), lv("y", 3)], True{}, lx.ste("= 1, 2", pos, col, nl, prev, L.Env{T.units("x, y = 1, 2"), fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.let.old([lv("x", 0), lv("y", 3)], True{})(lx.ste("= 1, 2", pos, col, nl, prev, L.Env{T.units("x, y = 1, 2"), fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.let(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.let.noeq:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.let.st([lv("x", 0)], True{}, lx.ste(": 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.let.old([lv("x", 0)], True{})(lx.ste(": 1", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.let.noeq(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.let.plus:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.let.st([lv("x", 0), lv("y", 3)], True{}, lx.ste("= 1", pos, col, nl, prev, L.Env{T.units("x, +y = 1"), fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.let.old([lv("x", 0), lv("y", 3)], True{})(lx.ste("= 1", pos, col, nl, prev, L.Env{T.units("x, +y = 1"), fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.let.plus(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.let.plusok:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.let.st([lv("x", 0), lv("y", 3)], False{}, lx.ste("= 1", pos, col, nl, prev, L.Env{T.units("x, +y = 1"), fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.let.old([lv("x", 0), lv("y", 3)], False{})(lx.ste("= 1", pos, col, nl, prev, L.Env{T.units("x, +y = 1"), fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.let.plusok(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.typed:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.typed.sp(lv("v", 9), lv("U32", 4), R.P.span.go(0, lx.ste(" x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}))) == local.typed.old(lv("v", 9), lv("U32", 4), 0)(lx.ste(" x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.typed(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.v.end:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.v.end.st(lx.ste("  ; x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.v.end.old()(lx.ste("  ; x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.v.end(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}

law local.v.endnl:
  for +pos: U32
  for +col: U32
  for +nl: Bool
  for +prev: U32
  for +txt: List<&2, U32>
  for +fid: U32
  for +ns: String
  for +al: List<&2, L.Al>
  for +dir: String
  for +frs: U32
  for +sc: List<&2, L.Sc>
  for +dep: U32
  for +ann: List<&2, U32>
  for +bk: L.Bk
  for +ds: List<&2, C.Dcl>
  {Ps.local.v.end.st(lx.ste("  x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) == local.v.end.old()(lx.ste("  x", pos, col, nl, prev, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds})) : L.R<X.PV>}

def local.v.endnl(pos, col, nl, prev, txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds):
  {==}


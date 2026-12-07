import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Closed.bend as Cl
import ./KEq.bend as E

# A value does not step (val.stop), and a function on an argument is a
# value only where the function is (val.fn). Of any term of any book: no
# typing is asked. Both rest on the walk of a case tree: one that needs
# more arguments needed more before its last (need.cut).

def no2(-X: Type, e: {True{} == False{} : Bool}) -> X:
  E.no(X, Equal.sym(Bool, True{}, False{}, e))

# Arguments, and one more after them.
def snoc(xs: List<&2, S.Arg>, ex: S.Arg) -> List<&2, S.Arg>:
  match xs:
    case Nil{}:
      [ex]
    case Con{x, r}:
      x <> snoc(r, ex)

def need.if(c: Bool, -w1: S.W, -w2: S.W, hn: {S.w.need(S.w.if(c, w1)) == True{} : Bool}, k: {S.w.need(w1) == True{} : Bool} -> {S.w.need(w2) == True{} : Bool}) -> {S.w.need(S.w.if(c, w2)) == True{} : Bool}:
  match c:
    case True{}:
      k(hn)
    case False{}:
      hn

def need.pick(c: Bool, -a1: S.W, -b1: S.W, -a2: S.W, -b2: S.W, hn: {S.w.need(S.w.pick(c, a1, b1)) == True{} : Bool}, ka: {S.w.need(a1) == True{} : Bool} -> {S.w.need(a2) == True{} : Bool}, kb: {S.w.need(b1) == True{} : Bool} -> {S.w.need(b2) == True{} : Bool}) -> {S.w.need(S.w.pick(c, a2, b2)) == True{} : Bool}:
  match c:
    case True{}:
      ka(hn)
    case False{}:
      kb(hn)

# A walk that needs more arguments after one more needed more before it.
def need.cut(+t: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>, -ex: S.Arg, hn: {S.w.need(S.walk(t, e, snoc(xs, ex))) == True{} : Bool}) -> {S.w.need(S.walk(t, e, xs)) == True{} : Bool}:
  match t xs:
    case S.Lam{p, f} Nil{}:
      {==}
    case S.Lam{p, f} Con{S.Arg{q, x}, r}:
      need.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))), S.walk(f, x <> e, snoc(r, ex)), S.walk(f, x <> e, r), hn,
        h2 => need.cut(f, x <> e, r, ex, h2))
    case S.Prj{h} Nil{}:
      {==}
    case S.Prj{h} Con{S.Arg{q, S.Tup{r, a, b}}, s}:
      need.if(S.q.live(q), S.walk(h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> snoc(s, ex)), S.walk(h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s), hn,
        h2 => need.cut(h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s, ex, h2))
    case S.Prj{h} Con{S.Arg{q, S.Var{i}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Ref{r}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Ann{y, z}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Let{l, y, z}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Typ{y}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Min{y, z}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.All{l, y, z}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Lam{l, y}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Ap{l, y, z}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Sig{l, y, z}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Prj{y}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Enu{ks}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Lab{l}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Mat{l, y, z}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Efq{}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Eql{y, z, o}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Rfl{}}, s}:
      hn
    case S.Prj{h} Con{S.Arg{q, S.Rwt{y, z, o}}, s}:
      hn
    case S.Mat{k, h, m} Nil{}:
      {==}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Lab{j}}, s}:
      need.if(S.q.live(q), S.w.pick(Nat.is_eq(j, k), S.walk(h, e, snoc(s, ex)), S.walk(m, e, S.Arg{q, S.Lab{j}} <> snoc(s, ex))), S.w.pick(Nat.is_eq(j, k), S.walk(h, e, s), S.walk(m, e, S.Arg{q, S.Lab{j}} <> s)), hn,
        h2 => need.pick(Nat.is_eq(j, k), S.walk(h, e, snoc(s, ex)), S.walk(m, e, S.Arg{q, S.Lab{j}} <> snoc(s, ex)), S.walk(h, e, s), S.walk(m, e, S.Arg{q, S.Lab{j}} <> s), h2,
          h3 => need.cut(h, e, s, ex, h3),
          h3 => need.cut(m, e, S.Arg{q, S.Lab{j}} <> s, ex, h3)))
    case S.Mat{k, h, m} Con{S.Arg{q, S.Var{i}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Ref{r}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Ann{y, z}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Let{l, y, z}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Typ{y}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Min{y, z}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.All{l, y, z}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Lam{l, y}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Ap{l, y, z}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Sig{l, y, z}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Tup{l, y, z}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Prj{y}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Enu{ks}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Mat{l, y, z}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Efq{}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Eql{y, z, o}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Rfl{}}, s}:
      hn
    case S.Mat{k, h, m} Con{S.Arg{q, S.Rwt{y, z, o}}, s}:
      hn
    case S.Efq{} Nil{}:
      {==}
    case S.Efq{} Con{S.Arg{q, x}, s}:
      hn
    case S.Ap{q, f, S.Var{v}} s:
      need.pick(S.takes(S.head(f)), S.walk(f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> snoc(s, ex)), S.Leaf{S.spine(snoc(s, ex), S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{e, 0n}))}, S.walk(f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> s), S.Leaf{S.spine(s, S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{e, 0n}))}, hn,
        h2 => need.cut(f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> s, ex, h2),
        h2 => h2)
    case S.Ap{q, f, S.Ref{r}} s:
      hn
    case S.Ap{q, f, S.Ann{y, z}} s:
      hn
    case S.Ap{q, f, S.Let{l, y, z}} s:
      hn
    case S.Ap{q, f, S.Typ{y}} s:
      hn
    case S.Ap{q, f, S.Min{y, z}} s:
      hn
    case S.Ap{q, f, S.All{l, y, z}} s:
      hn
    case S.Ap{q, f, S.Lam{l, y}} s:
      hn
    case S.Ap{q, f, S.Ap{l, y, z}} s:
      hn
    case S.Ap{q, f, S.Sig{l, y, z}} s:
      hn
    case S.Ap{q, f, S.Tup{l, y, z}} s:
      hn
    case S.Ap{q, f, S.Prj{y}} s:
      hn
    case S.Ap{q, f, S.Enu{ks}} s:
      hn
    case S.Ap{q, f, S.Lab{l}} s:
      hn
    case S.Ap{q, f, S.Mat{l, y, z}} s:
      hn
    case S.Ap{q, f, S.Efq{}} s:
      hn
    case S.Ap{q, f, S.Eql{y, z, o}} s:
      hn
    case S.Ap{q, f, S.Rfl{}} s:
      hn
    case S.Ap{q, f, S.Rwt{y, z, o}} s:
      hn
    case S.Var{i} s:
      hn
    case S.Ref{r} s:
      hn
    case S.Ann{y, z} s:
      hn
    case S.Let{l, y, z} s:
      hn
    case S.Typ{y} s:
      hn
    case S.Min{y, z} s:
      hn
    case S.All{l, y, z} s:
      hn
    case S.Sig{l, y, z} s:
      hn
    case S.Tup{l, y, z} s:
      hn
    case S.Enu{ks} s:
      hn
    case S.Lab{l} s:
      hn
    case S.Eql{y, z, o} s:
      hn
    case S.Rfl{} s:
      hn
    case S.Rwt{y, z, o} s:
      hn

# The arguments of a call, with one more after them.
def args.snoc(t: S.Tm, ys: List<&2, S.Arg>, -ex: S.Arg) -> {S.args(t, snoc(ys, ex)) == snoc(S.args(t, ys), ex) : List<&2, S.Arg>}:
  match t:
    case S.Ap{q, f, x}:
      args.snoc(f, S.Arg{q, x} <> ys, ex)
    case S.Var{i}:
      {==}
    case S.Ref{r}:
      {==}
    case S.Ann{y, z}:
      {==}
    case S.Let{l, y, z}:
      {==}
    case S.Typ{y}:
      {==}
    case S.Min{y, z}:
      {==}
    case S.All{l, y, z}:
      {==}
    case S.Lam{l, y}:
      {==}
    case S.Sig{l, y, z}:
      {==}
    case S.Tup{l, y, z}:
      {==}
    case S.Prj{y}:
      {==}
    case S.Enu{ks}:
      {==}
    case S.Lab{l}:
      {==}
    case S.Mat{l, y, z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{y, z, o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{y, z, o}:
      {==}

def call.go.cut(d: Maybe<&2, S.Def>, +xs: List<&2, S.Arg>, -ex: S.Arg, hn: {S.w.need(S.call.go(d, snoc(xs, ex))) == True{} : Bool}) -> {S.w.need(S.call.go(d, xs)) == True{} : Bool}:
  match d:
    case None{}:
      hn
    case Some{S.Def{a, v}}:
      need.cut(v, [], xs, ex, hn)

def call.at.cut(+bk: S.Book, t: S.Tm, +xs: List<&2, S.Arg>, -ex: S.Arg, hn: {S.w.need(S.call.at(t, bk, snoc(xs, ex))) == True{} : Bool}) -> {S.w.need(S.call.at(t, bk, xs)) == True{} : Bool}:
  match t:
    case S.Ref{r}:
      call.go.cut(List.get(&2, S.Def, bk, r), xs, ex, hn)
    case S.Var{i}:
      hn
    case S.Ann{y, z}:
      hn
    case S.Let{l, y, z}:
      hn
    case S.Typ{y}:
      hn
    case S.Min{y, z}:
      hn
    case S.All{l, y, z}:
      hn
    case S.Lam{l, y}:
      hn
    case S.Ap{l, y, z}:
      hn
    case S.Sig{l, y, z}:
      hn
    case S.Tup{l, y, z}:
      hn
    case S.Prj{y}:
      hn
    case S.Enu{ks}:
      hn
    case S.Lab{l}:
      hn
    case S.Mat{l, y, z}:
      hn
    case S.Efq{}:
      hn
    case S.Eql{y, z, o}:
      hn
    case S.Rfl{}:
      hn
    case S.Rwt{y, z, o}:
      hn

# A call that needs more arguments: so does the call before its last.
def call.cut(+bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, hn: {S.w.need(S.call(bk, S.Ap{q, f, x})) == True{} : Bool}) -> {S.w.need(S.call(bk, f)) == True{} : Bool}:
  call.at.cut(bk, S.head(f), S.args(f, []), S.Arg{q, x},
    (%args.snoc(f, [], S.Arg{q, x}) : {S.w.need(S.call.at(S.head(f), bk, _)) == True{} : Bool}; hn))

def val.fn.go(+bk: S.Book, +t: S.Tm, e3: {S.val(t, True{}, bk) == True{} : Bool}, nc: {S.w.need(S.call(bk, t)) == True{} : Bool}) -> {S.val(t, False{}, bk) == True{} : Bool}:
  match t:
    case S.Ref{r}:
      nc
    case S.Ap{l, y, z}:
      Cl.and.i(Bool.and(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk))), S.w.need(S.call(bk, S.Ap{l, y, z})), e3, nc)
    case S.Var{i}:
      E.no({S.val(S.Var{i}, False{}, bk) == True{} : Bool}, e3)
    case S.Ann{y, z}:
      E.no({S.val(S.Ann{y, z}, False{}, bk) == True{} : Bool}, e3)
    case S.Let{l, y, z}:
      E.no({S.val(S.Let{l, y, z}, False{}, bk) == True{} : Bool}, e3)
    case S.Typ{y}:
      E.no({S.val(S.Typ{y}, False{}, bk) == True{} : Bool}, e3)
    case S.Min{y, z}:
      E.no({S.val(S.Min{y, z}, False{}, bk) == True{} : Bool}, e3)
    case S.All{l, y, z}:
      E.no({S.val(S.All{l, y, z}, False{}, bk) == True{} : Bool}, e3)
    case S.Lam{l, y}:
      E.no({S.val(S.Lam{l, y}, False{}, bk) == True{} : Bool}, e3)
    case S.Sig{l, y, z}:
      E.no({S.val(S.Sig{l, y, z}, False{}, bk) == True{} : Bool}, e3)
    case S.Tup{l, y, z}:
      E.no({S.val(S.Tup{l, y, z}, False{}, bk) == True{} : Bool}, e3)
    case S.Prj{y}:
      E.no({S.val(S.Prj{y}, False{}, bk) == True{} : Bool}, e3)
    case S.Enu{ks}:
      E.no({S.val(S.Enu{ks}, False{}, bk) == True{} : Bool}, e3)
    case S.Lab{l}:
      E.no({S.val(S.Lab{l}, False{}, bk) == True{} : Bool}, e3)
    case S.Mat{l, y, z}:
      E.no({S.val(S.Mat{l, y, z}, False{}, bk) == True{} : Bool}, e3)
    case S.Efq{}:
      E.no({S.val(S.Efq{}, False{}, bk) == True{} : Bool}, e3)
    case S.Eql{y, z, o}:
      E.no({S.val(S.Eql{y, z, o}, False{}, bk) == True{} : Bool}, e3)
    case S.Rfl{}:
      E.no({S.val(S.Rfl{}, False{}, bk) == True{} : Bool}, e3)
    case S.Rwt{y, z, o}:
      E.no({S.val(S.Rwt{y, z, o}, False{}, bk) == True{} : Bool}, e3)

# A function on an argument is a value only where the function is one.
def val.fn(+bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, +e: {S.val(S.Ap{q, f, x}, False{}, bk) == True{} : Bool}) -> {S.val(f, False{}, bk) == True{} : Bool}:
  val.fn.go(bk, f,
    G.and.l(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), G.and.l(Bool.and(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk))), S.w.need(S.call(bk, S.Ap{q, f, x})), e)),
    call.cut(bk, q, f, x, G.and.r(Bool.and(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk))), S.w.need(S.call(bk, S.Ap{q, f, x})), e)))

def leaf.none(w: S.W, e: {S.w.need(w) == True{} : Bool}) -> {S.step.leaf(w) == None{} : Maybe<&2, S.Tm>}:
  match w:
    case S.Need{}:
      {==}
    case S.Leaf{t}:
      E.no({S.step.leaf(S.Leaf{t}) == None{} : Maybe<&2, S.Tm>}, e)
    case S.Stuck{}:
      {==}

# Live and not yet a value: no, where it is dead or a value.
def nw(lq: Bool, vx: Bool, e: {Bool.or(Bool.not(lq), vx) == True{} : Bool}) -> {Bool.and(lq, Bool.not(vx)) == False{} : Bool}:
  match lq vx:
    case True{} True{}:
      {==}
    case True{} False{}:
      E.no({True{} == False{} : Bool}, e)
    case False{} v:
      {==}

def fire.none(+bk: S.Book, +q: S.Q, +t: S.Tm, +x: S.Tm, e3: {S.val(t, True{}, bk) == True{} : Bool}, e2: {S.w.need(S.call(bk, S.Ap{q, t, x})) == True{} : Bool}) -> {S.fire(t, q, x, bk) == None{} : Maybe<&2, S.Tm>}:
  match t:
    case S.Ref{r}:
      leaf.none(S.call(bk, S.Ap{q, S.Ref{r}, x}), e2)
    case S.Ap{l, y, z}:
      leaf.none(S.call(bk, S.Ap{q, S.Ap{l, y, z}, x}), e2)
    case S.Var{i}:
      E.no({S.fire(S.Var{i}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Ann{y, z}:
      E.no({S.fire(S.Ann{y, z}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Let{l, y, z}:
      E.no({S.fire(S.Let{l, y, z}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Typ{y}:
      E.no({S.fire(S.Typ{y}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Min{y, z}:
      E.no({S.fire(S.Min{y, z}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.All{l, y, z}:
      E.no({S.fire(S.All{l, y, z}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Lam{l, y}:
      E.no({S.fire(S.Lam{l, y}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Sig{l, y, z}:
      E.no({S.fire(S.Sig{l, y, z}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Tup{l, y, z}:
      E.no({S.fire(S.Tup{l, y, z}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Prj{y}:
      E.no({S.fire(S.Prj{y}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Enu{ks}:
      E.no({S.fire(S.Enu{ks}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Lab{l}:
      E.no({S.fire(S.Lab{l}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Mat{l, y, z}:
      E.no({S.fire(S.Mat{l, y, z}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Efq{}:
      E.no({S.fire(S.Efq{}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Eql{y, z, o}:
      E.no({S.fire(S.Eql{y, z, o}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Rfl{}:
      E.no({S.fire(S.Rfl{}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)
    case S.Rwt{y, z, o}:
      E.no({S.fire(S.Rwt{y, z, o}, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)

def ap.stop.go(sf: Maybe<&2, S.Tm>, vf: Bool, wx: Bool, -sx: Maybe<&2, S.Tm>, -q: S.Q, -f: S.Tm, -x: S.Tm, -bk: S.Book, esf: {sf == None{} : Maybe<&2, S.Tm>}, evf: {vf == True{} : Bool}, ewx: {wx == False{} : Bool}, efr: {S.fire(f, q, x, bk) == None{} : Maybe<&2, S.Tm>}) -> {S.step.ap(sf, vf, wx, sx, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}:
  %Equal.sym(Maybe<&2, S.Tm>, sf, None{}, esf) : {S.step.ap(_, vf, wx, sx, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
  %Equal.sym(Bool, vf, True{}, evf) : {S.step.ap(None{}, _, wx, sx, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
  %Equal.sym(Bool, wx, False{}, ewx) : {S.step.ap(None{}, True{}, _, sx, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
  efr

def tup.stop.go(wa: Bool, -p: Bool, -sa: Maybe<&2, S.Tm>, sb: Maybe<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, ewa: {wa == False{} : Bool}, esb: {sb == None{} : Maybe<&2, S.Tm>}) -> {S.step.tup(wa, p, sa, sb, q, a, b) == None{} : Maybe<&2, S.Tm>}:
  %Equal.sym(Bool, wa, False{}, ewa) : {S.step.tup(_, p, sa, sb, q, a, b) == None{} : Maybe<&2, S.Tm>}
  %Equal.sym(Maybe<&2, S.Tm>, sb, None{}, esb) : {S.step.tup(False{}, p, sa, _, q, a, b) == None{} : Maybe<&2, S.Tm>}
  {==}

# A value does not step, on one lane or on every lane.
def val.stop(+bk: S.Book, +p: Bool, +t: S.Tm, +e: {S.val(t, False{}, bk) == True{} : Bool}) -> {S.step(t, p, bk) == None{} : Maybe<&2, S.Tm>}:
  match t:
    case S.Ref{r}:
      leaf.none(S.call(bk, S.Ref{r}), e)
    case S.Ap{l, y, z}:
      ap.stop.go(S.step(y, p, bk), S.val(y, False{}, bk), Bool.and(S.q.live(l), Bool.not(S.val(z, False{}, bk))), S.step(z, p, bk), l, y, z, bk,
        val.stop(bk, p, y, val.fn(bk, l, y, z, e)),
        val.fn(bk, l, y, z, e),
        nw(S.q.live(l), S.val(z, False{}, bk), G.and.r(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk)), G.and.l(Bool.and(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk))), S.w.need(S.call(bk, S.Ap{l, y, z})), e))),
        fire.none(bk, l, y, z,
          G.and.l(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk)), G.and.l(Bool.and(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk))), S.w.need(S.call(bk, S.Ap{l, y, z})), e)),
          G.and.r(Bool.and(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk))), S.w.need(S.call(bk, S.Ap{l, y, z})), e)))
    case S.Tup{l, y, z}:
      tup.stop.go(Bool.and(S.q.live(l), Bool.not(S.val(y, False{}, bk))), p, S.step(y, p, bk), S.step(z, p, bk), l, y, z,
        nw(S.q.live(l), S.val(y, False{}, bk), G.and.l(Bool.or(Bool.not(S.q.live(l)), S.val(y, False{}, bk)), S.val(z, False{}, bk), e)),
        val.stop(bk, p, z, G.and.r(Bool.or(Bool.not(S.q.live(l)), S.val(y, False{}, bk)), S.val(z, False{}, bk), e)))
    case S.Var{i}:
      E.no({S.step(S.Var{i}, p, bk) == None{} : Maybe<&2, S.Tm>}, e)
    case S.Ann{y, z}:
      E.no({S.step(S.Ann{y, z}, p, bk) == None{} : Maybe<&2, S.Tm>}, e)
    case S.Let{l, y, z}:
      E.no({S.step(S.Let{l, y, z}, p, bk) == None{} : Maybe<&2, S.Tm>}, e)
    case S.Min{y, z}:
      E.no({S.step(S.Min{y, z}, p, bk) == None{} : Maybe<&2, S.Tm>}, e)
    case S.Rwt{y, z, o}:
      E.no({S.step(S.Rwt{y, z, o}, p, bk) == None{} : Maybe<&2, S.Tm>}, e)
    case S.Typ{y}:
      {==}
    case S.All{l, y, z}:
      {==}
    case S.Lam{l, y}:
      {==}
    case S.Sig{l, y, z}:
      {==}
    case S.Prj{y}:
      {==}
    case S.Enu{ks}:
      {==}
    case S.Lab{l}:
      {==}
    case S.Mat{l, y, z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{y, z, o}:
      {==}
    case S.Rfl{}:
      {==}

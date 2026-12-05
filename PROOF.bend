import Base
import ./Spec.bend as S
import ./LAWS.bend as L
import ./impl/proof/Par.bend as Par

def L.beta(bk, q, p, f, x):
  Par.conv(bk, S.Ap{q, S.Lam{p, f}, x}, S.inst(f, x),
    S.Par.beta{q, p, f, f, x, x, Par.refl(bk, f), Par.refl(bk, x), {==}, {==}})

def L.split(bk, q, r, h, a, b):
  Par.conv(bk, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, S.Ap{q, S.Ap{S.q.fld(r, q), h, a}, b},
    S.Par.split{q, r, h, h, a, a, b, b, Par.refl(bk, h), Par.refl(bk, a), Par.refl(bk, b), {==}, {==}})

def L.hit(bk, q, k, h, m):
  Par.conv(bk, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, h,
    S.Par.hit{q, k, h, h, m, Par.refl(bk, h), {==}, {==}})

def L.miss(bk, q, j, k, h, m, ne):
  Par.conv(bk, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, S.Ap{q, m, S.Lab{j}},
    S.Par.miss{q, j, k, h, m, m, ne, Par.refl(bk, m), {==}, {==}})

def L.unfold(bk, k, T, v, at, closed):
  Par.conv(bk, S.Ref{k}, v, S.Par.delta{k, T, v, at, closed, {==}, {==}})

def L.cast(bk, P, f):
  Par.conv(bk, S.Rwt{S.Rfl{}, P, f}, f, S.Par.cast{P, f, f, Par.refl(bk, f), {==}, {==}})

def L.dependent(bk, g, q, f, x, A, B, df, dx):
  S.Typed.ap{q, f, x, A, B, df, dx, {==}, {==}}

def L.one_universe(bk, g):
  (S.Typed.typ{S.Lab{1n}, S.Typed.lab{1n, S.QS(), {==}, {==}, {==}}, {==}, {==}},
   S.Typed.typ{S.Lab{2n}, S.Typed.lab{2n, S.QS(), {==}, {==}, {==}}, {==}, {==}})

def L.one(bk, ok, n, k):
  {==}

def L.many(bk, ok, n, k):
  {==}

def L.gpu(bk, ok, n, k):
  {==}

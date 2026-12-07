import Base
import ./Spec.bend as S
import ./LAWS.bend as L
import ./impl/proof/Par.bend as Par
import ./impl/proof/Dev.bend as Dev
import ./impl/proof/Joins.bend as Joins
import ./impl/proof/Equal.bend as Eq
import ./impl/proof/Preserved.bend as Pres
import ./impl/proof/Canon.bend as Canon
import ./impl/proof/Data.bend as Dt
import ./impl/proof/Run.bend as Run
import ./impl/proof/Fuel.bend as Fuel
import ./impl/proof/Checked.bend as Checked
import ./impl/proof/Affine.bend as Affine
import ./impl/proof/Notation.bend as Notation

# The proofs of Bend's laws. Each is short here: its lemmas are in
# impl/proof/, one module a family, each checked on its own
# (bend impl/proof/X.bend --verdict). A law with no def below is open;
# impl/NOTES.md says which, and why.

# 1. What terms compute to
# ------------------------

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

# joins: every step from a term steps on to the term's complete
# development (Dev.tri), so a step and a path close, and so do two paths.
def L.joins(bk, a, b, c, l, r):
  Joins.joins(bk, a, b, c, l, c, Dev.dev(bk, a), {==}, {==}, r)

# 2. Which terms have which types
# -------------------------------

def L.dependent(bk, g, q, f, x, A, B, df, dx):
  S.Typed.ap{q, f, x, A, B, df, dx, {==}, {==}}

def L.one_universe(bk, g):
  (S.Typed.typ{S.Lab{1n}, S.Typed.lab{1n, S.QS(), {==}, {==}, {==}}, {==}, {==}},
   S.Typed.typ{S.Lab{2n}, S.Typed.lab{2n, S.QS(), {==}, {==}, {==}}, {==}, {==}})

# equal: {==} has an equality type only by Typed.rfl, which holds a
# conversion, and through types that fit; what fits an equality type
# converts with it, and conversions compose (joins).
def L.equal(bk, g, a, b, T, d):
  Eq.equal(bk, g, a, b, T, d)

# preserved: by induction on the typing. A step inside a term goes to its
# parts; a step that computes is met by what the typing of its redex says
# (generation), by what fits a function type, and by typing under a
# substitution.
def L.preserved(bk, w, g, t, u, T, d, p):
  Pres.sr(bk, w, g, t, u, T, d, p)

# empty: a closed value's typing ends with the rule of its form, so its
# type is fitted by a type of that rule's form (a call that needs more
# arguments computes to a node of its def's case tree, a lambda or a
# match, at the call's type). What fits a set of labels has that form: so
# the value is a label, of a set with none.
def L.empty(bk, w, t, v, d):
  Canon.empty(bk, w, t, v, d)

# data: by induction on the value. Its type is fitted by a type of its
# form's, and no kind and no function type fits a type of kind Data (only
# Data fits Data: 2n is the top quantity), so it is no type, no function
# and no call. A pair's type is then a pair type of kind Data, and so are
# its live fields' types.
def L.data(bk, w, t, T, v, d, k):
  Dt.data(bk, w, t, T, v, d, k)

# 3. How terms run, and what a run costs
# --------------------------------------

# run: by induction on the term. A step into a part is the part's path,
# there; a value on its argument is beta, split, hit or miss; a call that
# leaves its def's case tree is the def's name unfolded and then the
# walk's own path (impl/proof/Walk.bend).
def L.run(bk, w, p, t, u, s):
  Run.run(bk, w, p, t, u, s)

def L.fuel(p, n, m, bk, t, v, h):
  Fuel.fuel(p, n, m, bk, t, v, h)

def L.lanes.span(k, r):
  Fuel.lanes.span(k, r)

# 4. The implementation
# ---------------------

# sound: the checker asks, among its three tests, that the kernel accepts
# the book (impl/Kernel.bend: upstream's kernel on the calculus's own
# terms), and each of the kernel's rules is one of the typing rules: its
# machine goes by the calculus's steps (impl/proof/Wnf.bend), so a type
# converts with its weak head normal form; its tests of conversion, of
# the quantity order and of fitting say what the calculus's do
# (impl/proof/KConv.bend); and so what it infers or checks is typed
# (impl/proof/Sound.bend).
def L.sound(bk, ok):
  Checked.sound(bk, ok)

# progress: the book is well typed (sound) and its bodies are affine. By
# induction on the typing. A function on an argument, both values, fires:
# its typing says what the argument is (impl/proof/Fire.bend). A def's
# name on values walks its def's case tree, and the walk is never stuck:
# each node meets its argument as its typing says, the typing going along
# the walk by preserved, and a variable the tree hands on to a node is a
# value, since the tree is affine (impl/proof/Progress.bend).
def L.progress(bk, ok, t, T, d):
  Checked.progress(bk, ok, t, T, d)

def L.affine(bk, ok, k, T, v, at):
  Affine.affine(bk, ok, k, T, v, at)

# B.one, B.many and B.gpu are the calculus's own evaluator.
def L.one(bk, ok, n, k):
  {==}

def L.many(bk, ok, n, k):
  {==}

def L.gpu(bk, ok, n, k):
  {==}

def L.read_show(p):
  Notation.read_show(p)

def L.lower_same(p):
  Notation.lower_same(p)

def L.lower_idem(p):
  Notation.lower_idem(p)

def L.lower_plain(p, h):
  Notation.lower_plain(p, h)

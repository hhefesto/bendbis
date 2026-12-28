import Base
import ./Cb.bend as Cb

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Leaf: defs the pool runs whole on one thread, named at build time.
#
# The runtime splits a program's defs in two: those that can reach a fork
# (or apply a closure, when some lambda can) run as tasks with their
# frames on the heap, so that a fork inside them can hand its halves to
# other threads; the others (fork-free: FID_T's nofk) run on the stack,
# as one thread runs the whole program. The split is by reachability
# alone, and it is only a choice of how to run: a def run on the stack
# takes none of the forks under it and gives the same answer.
#
# BENDBIS_LEAF names defs to run that way whatever they reach, separated
# by commas: each a def's key (its file's namespace, ":", its name), whole
# or from a "/" on, as "Levenberg:lanes.seq" or
# "bend-json/Double:db.if". A leaf's segments are fork-free in FID_T, and
# reaching a leaf makes no def forking. Unset or empty: none, the C as
# without it.
#
# What it is for (AASpectra's fits, perf/README.md there, 2026-12-27):
#
# - A fork's branches that are each long and as many as the threads: with
#   the branch a leaf, each runs whole on its thread at the stack's speed.
#   Left to the pool, a branch that forks further down is first run up to
#   that fork by the thread that grows the turn, one branch after the
#   other, and then goes on in heap frames, stopping at every turn's end.
# - A def that applies a closure which never forks (a lazy choice given
#   two thunks): one such def makes every def over it a forking one, and
#   the code between the program's real forks runs in heap frames.
#
# A name that matches no def is an error: the build fails.

def KEY() -> String:
  "bendbis leaf"

def put.at(none: Bool, v: String, m: Map<&2, Cb.Ef>) -> Map<&2, Cb.Ef>:
  match none:
    case True{}:
      m
    case False{}:
      Map.set(&2, Cb.Ef, m, KEY(), Cb.Ef{"", v, None{}})

# the env's value into the emitter's map (unset or empty: nothing)
def put(r: Result<&1, &1, U32 & String, String>, m: Map<&2, Cb.Ef>) -> Map<&2, Cb.Ef>:
  match r:
    case Done{+v}:
      put.at(String.is_empty(v), v, m)
    case Fail{e}:
      m

def names.some(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, r}:
      +tl = names.some(r)
      Bool.pick(List<&2, String>, String.is_empty(x), tl, x <> tl)

# the names given
def names(n: Maybe<&2, Cb.Ef>) -> List<&2, String>:
  match n:
    case None{}:
      Nil{}
    case Some{Cb.Ef{p, m, s}}:
      names.some(String.split(m, Chr{44}))

# a def's key is the name, whole or from a "/" on
def one(+k: String, +n: String) -> Bool:
  Bool.or(String.eq(k, n), String.ends_with(k, "/" ++ n))

# a def's key is one of the names
def among(+k: String, ns: List<&2, String>) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{+n, r}:
      Bool.or(one(k, n), among(k, r))

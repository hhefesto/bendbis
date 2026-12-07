import Base
import ../Spec.bend as S
import ./Ast.bend as A
import ./Parse.bend as P
import ./Elab.bend as E
import ./Eval.bend as V
import ./Check.bend as C
import ./Show.bend as W
import ./Map.bend as M
import ./Compile.bend as K
import ./Term.bend as R
import ./Lower.bend as L
import ./Gpu.bend as G
import ./Kernel.bend as Kn

# The command: bendbis FILE.bend [--check-only | --verdict | -o OUT],
# bendbis lower
# FILE.bend [--lib PATH], bendbis lib.
# It reads the file and what it imports, makes their book, checks it, and
# runs main.

# Files and paths
# ---------------

def cat.fin(r: File & Result<&1, &1, U32 & String, String>) -> IO(String):
  (f2, res) = r
  do IO<String>:
    File.close(f2)
    IO.pass(String, res)

def cat(path: String) -> IO(String):
  do IO<String>:
    f : File <- IO.try(File, File.open(path, "r"))
    r : File & Result<&1, &1, U32 & String, String> <- File.read(f, 1000000000)
    cat.fin(r)

def seg.kind(+s: String) -> Nat:
  E.pkn(Bool.or(String.is_empty(s), String.eq(s, ".")), 0n, E.pkn(String.eq(s, ".."), 1n, 2n))

def seg.push(k: Nat, s: String, acc: List<&2, String>) -> List<&2, String>:
  match k acc:
    case 0n a:
      a
    case 1n Nil{}:
      [".."]
    case 1n Con{+h, +t}:
      Bool.pick(List<&2, String>, String.eq(h, ".."), Con{"..", Con{h, t}}, t)
    case j a:
      Con{s, a}

def segs.norm(xs: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      List.reverse(&2, String, acc)
    case Con{+s, r}:
      segs.norm(r, seg.push(seg.kind(s), s, acc))

# a path with no "." and no ".." inside
def norm(+p: String) -> String:
  Bool.pick(String, String.starts_with(p, "/"), "/", "") ++ String.join(segs.norm(String.split(p, '/'), Nil{}), "/")

def dot(+p: String) -> String:
  Bool.pick(String, String.is_empty(p), ".", p)

def dir(p: String) -> String:
  dot(norm(p ++ "/.."))

def join(d: String, +rel: String) -> String:
  Bool.pick(String, String.starts_with(rel, "/"), norm(rel), norm(d ++ "/" ++ rel))

# A file of the program, read: where there is none (or it cannot be
# opened), a text that is no declaration, so that the program is refused
# as one whose file could not be read, where upstream says "no such
# file" and refuses (the reason said is not upstream's).
def cat.open(r: Result<&1, &1, U32 & String, File>) -> IO(String):
  match r:
    case Done{f}:
      do IO<String>:
        r2 : File & Result<&1, &1, U32 & String, String> <- File.read(f, 1000000000)
        cat.fin(r2)
    case Fail{e}:
      IO.pure(String, ")")

def cat.soft(path: String) -> IO(String):
  IO.bind(Result<&1, &1, U32 & String, File>, String, File.open(path, "r"), r => cat.open(r))

# Modules
# -------

type Imp is Data:
  Imp{+path: String, +as: String}

# the files seen (a: a path, pre: its names' prefix) and those read, the
# last first
type LS is Data:
  LS{+mods: List<&2, E.Mod>, +seen: List<&2, E.AL>}

def imp.kind(+p: String) -> Nat:
  E.pkn(Bool.or(String.is_empty(p), String.eq(p, "Base")), 0n, E.pkn(String.eq(p, "F64"), 1n, 2n))

def imp.mk(k: Nat, p: String, as: String, d: String, home: String) -> List<&2, Imp>:
  match k:
    case 0n:
      Nil{}
    case 1n:
      [Imp{home ++ "/lib/F64.bend", "F64"}]
    case j:
      [Imp{join(d, p), as}]

def imps(ds: List<&2, A.Decl>, +d: String, +home: String) -> List<&2, Imp>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{A.DImp{+p, as}, r}:
      List.append(&2, Imp, imp.mk(imp.kind(p), p, as, d, home), imps(r, d, home))
    case Con{o, r}:
      imps(r, d, home)

def seen.hit(seen: List<&2, E.AL>, p: String) -> Bool:
  match seen:
    case Nil{}:
      False{}
    case Con{E.AL{a, pre}, r}:
      String.eq(a, p)

def seen.pre(seen: List<&2, E.AL>, hit: Bool, +p: String) -> Maybe<&2, String>:
  match seen hit:
    case Nil{} h:
      None{}
    case Con{E.AL{a, pre}, r} True{}:
      Some{pre}
    case Con{e, +r} False{}:
      seen.pre(r, seen.hit(r, p), p)

def pre.used(seen: List<&2, E.AL>, +p: String) -> Bool:
  match seen:
    case Nil{}:
      False{}
    case Con{E.AL{a, pre}, r}:
      Bool.or(String.eq(pre, p), pre.used(r, p))

# a file's prefix: none for the first, its import's name and '~' for
# another, with a number where that is taken
def mk.pre(+hint: String, +seen: List<&2, E.AL>) -> String:
  Bool.pick(String, String.is_empty(hint), "",
    Bool.pick(String, pre.used(seen, hint ++ "~"), hint ++ "~" ++ Nat.show(List.length(&2, E.AL, seen)) ++ "~", hint ++ "~"))

def als.of(xs: List<&2, Imp>, +seen: List<&2, E.AL>) -> List<&2, E.AL>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Imp{+path, as}, r}:
      Con{E.AL{as ++ ".", Maybe.default(&2, String, seen.pre(seen, seen.hit(seen, path), path), "?")}, als.of(r, seen)}

def ls.has(st: LS, +p: String) -> Bool:
  match st:
    case LS{mods, +seen}:
      Maybe.is_some(&2, String, seen.pre(seen, seen.hit(seen, p), p))

def ls.add(st: LS, pre: String, ds: List<&2, A.Decl>, all: List<&2, Imp>) -> LS:
  match st:
    case LS{mods, +seen}:
      LS{Con{E.Mod{E.FX{pre, als.of(all, seen), False{}}, ds}, mods}, seen}

type LO is Data:
  LF{+path: String, +hint: String, +st: LS}
  LG{+seen: Bool, +path: String, +hint: String, +st: LS}
  LP{+pre: String, +ds: List<&2, A.Decl>, +all: List<&2, Imp>, +todo: List<&2, Imp>, +st: LS}

def lp(+path: String, +hint: String, +ds: List<&2, A.Decl>, st: LS, +home: String) -> LO:
  match st:
    case LS{mods, +seen}:
      LP{mk.pre(hint, seen), ds, imps(ds, dir(path), home), imps(ds, dir(path), home), LS{mods, Con{E.AL{path, mk.pre(hint, seen)}, seen}}}

# Read a file and, before it, the files it imports.
def load(+fuel: Nat, op: LO, +home: String) -> IO(LS):
  match fuel op:
    case 0n LF{path, hint, st}:
      IO.pure(LS, st)
    case 0n LG{s, path, hint, st}:
      IO.pure(LS, st)
    case 0n LP{pre, ds, all, todo, st}:
      IO.pure(LS, st)
    case 1n+f LF{path, hint, st}:
      load(f, LG{ls.has(st, path), path, hint, st}, home)
    case 1n+f LG{True{}, path, hint, st}:
      IO.pure(LS, st)
    case 1n+f LG{False{}, path, hint, st}:
      IO.bind(String, LS, cat.soft(path), text => load(f, lp(path, hint, P.parse(text), st, home), home))
    case 1n+f LP{pre, ds, all, Nil{}, st}:
      IO.pure(LS, ls.add(st, pre, ds, all))
    case 1n+f LP{pre, ds, all, Con{Imp{ip, ia}, r}, st}:
      IO.bind(LS, LS, load(f, LF{ip, ia, st}, home), st2 => load(f, LP{pre, ds, all, r, st2}, home))

# Checking
# --------

# the defs that do not check; one taken on trust (tr: @unsafe, or one of
# the machine's operations) is not asked
def fails(rs: List<&2, C.DR>, ns: List<&2, String>, +k: Nat, +tr: List<&2, Nat>) -> List<&2, String>:
  match rs ns:
    case Con{C.DNo{m}, rr} Con{n, nr}:
      List.append(&2, String, Bool.pick(List<&2, String>, S.mem(tr, k), Nil{}, [E.strip(n) ++ " (" ++ Nat.show(m) ++ ")"]), fails(rr, nr, 1n+k, tr))
    case Con{C.DOk{d}, rr} Con{n, nr}:
      fails(rr, nr, 1n+k, tr)
    case a b:
      Nil{}

def errs(ds: List<&2, A.Decl>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{A.DErr{m}, r}:
      1n+errs(r)
    case Con{o, r}:
      errs(r)

def mods.errs(ms: List<&2, E.Mod>) -> Nat:
  match ms:
    case Nil{}:
      0n
    case Con{E.Mod{fx, ds}, r}:
      Nat.add(errs(ds), mods.errs(r))

def lines(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{x, r}:
      "\n- " ++ x ++ lines(r)

# Running
# -------

def k.of(g: E.Glo, n: String) -> Nat:
  match g:
    case E.Glo{names, types, laws, bl}:
      E.k.of(M.get(E.GE, names, n))

def lab.of(g: E.Glo, n: String) -> Nat:
  match g:
    case E.Glo{names, types, laws, bl}:
      E.lab.of(M.get(E.GE, names, n))

def is.io(v: V.V, io: Nat) -> Bool:
  match v:
    case V.VRef{k, sp}:
      Nat.is_eq(k, io)
    case o:
      False{}

def def.ty(d: Maybe<&2, S.Def>) -> S.Tm:
  match d:
    case Some{S.Def{t, v}}:
      t
    case None{}:
      S.Rfl{}

# what a trace is at its head: 1 a Print, 2 a Halt, 3 an Exit, 0 its end
def tr.kind(+t: S.Tm, +g: E.Glo) -> Nat:
  E.pkn(Nat.is_eq(W.lab(t), lab.of(g, "#Print")), 1n, E.pkn(Nat.is_eq(W.lab(t), lab.of(g, "#Halt")), 2n, E.pkn(Nat.is_eq(W.lab(t), lab.of(g, "#Exit")), 3n, 0n)))

def text.of(+t: S.Tm, +g: E.Glo) -> String:
  W.str.val(t, lab.of(g, "#SCon"), lab.of(g, "#True"), Nat.is_eq(W.lab(t), lab.of(g, "#SCon")))

def u32.of(t: S.Tm, g: E.Glo) -> U32:
  U32.from_nat(W.u32.val(t, lab.of(g, "#True")))

# Do what a main's answer says: print each Print's text, in order.
def trace(t: S.Tm, k: Nat, +g: E.Glo) -> IO(Unit):
  match t k:
    case S.Tup{q, l, S.Tup{p, a, S.Tup{r, +b, e}}} 1n:
      do IO<Unit>:
        IO.print(text.of(a, g))
        trace(b, tr.kind(b, g), g)
    case S.Tup{q, l, S.Tup{p, a, S.Tup{r, b, e}}} 2n:
      do IO<Unit>:
        IO.print_err(text.of(b, g))
        IO.exit(u32.of(a, g))
    case S.Tup{q, l, S.Tup{p, a, e}} 3n:
      IO.exit(u32.of(a, g))
    case o j:
      IO.pure(Unit, Unit{})

# main on the continuation that ends the program
def io.tm(k: Nat, g: E.Glo) -> S.Tm:
  S.Ap{S.Q1{}, S.Ap{S.Q0{}, S.Ref{k}, S.Rfl{}}, S.Lam{S.Q1{}, S.Tup{S.Q1{}, S.Lab{lab.of(g, "#Emit")}, S.Tup{S.Q1{}, S.Var{0n}, S.Lab{0n}}}}}

def run.main(io: Bool, +bt: V.BT, +k: Nat, +g: E.Glo) -> IO(Unit):
  match io:
    case True{}:
      +t = V.quote(bt, 0n, V.eval(bt, Nil{}, io.tm(k, g)))
      trace(t, tr.kind(t, g), g)
    case False{}:
      IO.print(W.show(g, V.quote(bt, 0n, V.eval(bt, Nil{}, S.Ref{k}))))

def run.if(has: Bool, +bt: V.BT, +k: Nat, +g: E.Glo) -> IO(Unit):
  match has:
    case True{}:
      run.main(is.io(V.eval(bt, Nil{}, def.ty(V.df(bt, k))), k.of(g, "IO")), bt, k, g)
    case False{}:
      IO.print("ALL PROOFS CHECK\nUse --verdict for mathematical validity.")

def fail(+fs: List<&2, String>, +todo: Nat, +perr: Nat) -> IO(Unit):
  do IO<Unit>:
    IO.print("SOME PROOFS FAIL" ++ Bool.pick(String, Nat.is_gt(perr, 0n), "\nError: " ++ Nat.show(perr) ++ " declarations could not be read.", "")
      ++ Bool.pick(String, Nat.is_gt(todo, 0n), "\nError: " ++ Nat.show(todo) ++ " TODOs found.\nThe code is incomplete, and not a valid proof yet.", "")
      ++ Bool.pick(String, List.is_empty(&2, String, fs), "", "\nError: these defs do not check:" ++ lines(fs)))
    IO.exit(1)

# Building
# --------

def put.fin(r: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (f, res) = r
  do IO<Unit>:
    File.close(f)
    IO.pass(Unit, res)

def put(path: String, data: String) -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open(path, "w"))
    r : File & Result<&1, &1, U32 & String, Unit> <- File.write(f, data)
    put.fin(r)

def cc.end(ok: Bool, err: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        IO.print_err(err)
        IO.exit(1)

def cc.fin(r: U32 & (String & String)) -> IO(Unit):
  (st, oe) = r
  (o, e) = oe
  cc.end(U32.is_eq(st, 0), e)

def lcat(a: List<String>, b: List<String>) -> List<String>:
  match a:
    case Nil{}:
      b
    case Con{x, r}:
      Con{x, lcat(r, b)}

# What clang is given, through env (nixpkgs' wrapper adds its hardening,
# a stack protector and register zeroing, and drops -march=native, unless
# told not to): -O3, loops unrolled up to 32 times, no stack protector,
# thread-locals of an executable, no multiply joined to an add (an F32
# step is one operation, as its definition has it).
def cbase() -> List<String>:
  ["NIX_HARDENING_ENABLE=", "NIX_ENFORCE_NO_NATIVE=0", "clang", "-O3", "-w", "-fno-stack-protector", "-fomit-frame-pointer", "-ftls-model=local-exec", "-ffp-contract=off",
   "-mllvm", "-unroll-runtime", "-mllvm", "-unroll-max-count=32", "-mllvm", "-unroll-threshold=2000", "-mllvm", "-unroll-partial-threshold=2000"]

# The binary is built for the processor it is built on (its vector
# instructions too: -march=native, tuned as for any: its own tuning stops
# the unrolling a loop of x*a+c folds by), unless BENDBIS_PORTABLE is set: then
# for any x86-64, as upstream's is.
def native.flag(pe: Result<&1, &1, U32 & String, String>) -> List<String>:
  match pe:
    case Done{x}:
      []
    case Fail{e}:
      ["-march=native", "-mtune=generic"]

# clang builds the C the compiler wrote
def cc(+out: String) -> IO(Unit):
  do IO<Unit>:
    pe : Result<&1, &1, U32 & String, String> <- IO.get_env("BENDBIS_PORTABLE")
    r : U32 & (String & String) <- IO.try(U32 & (String & String), Process.run("env", lcat(cbase(), lcat(native.flag(pe), ["-o", out, out ++ ".c", "-lpthread", "-lm"])), "", 100000000, 600000))
    cc.fin(r)

# The device's file is there. clang builds the binary, with the device's
# file in it built for the CPU (--gpu sim runs the device's code here);
# the binary opens the driver's library itself, when a `!` first goes to
# the lane (rt/runtime.c), so it is linked with nothing of CUDA's. (It
# exports the loop --gpu sim runs, bb_gpu_sim: test/gpu/mockcuda.c, a
# driver for a machine with no card, runs a launch by it.)
def ccs(+out: String) -> IO(Unit):
  do IO<Unit>:
    pe : Result<&1, &1, U32 & String, String> <- IO.get_env("BENDBIS_PORTABLE")
    r : U32 & (String & String) <- IO.try(U32 & (String & String), Process.run("env", lcat(cbase(), lcat(native.flag(pe), ["-Wl,--export-dynamic-symbol=bb_gpu_sim", "-o", out, out ++ ".c", "-lpthread", "-x", "c", out ++ ".gpu.cu", "-lm", "-ldl"])), "", 100000000, 600000))
    cc.fin(r)

# nvcc ran (what it said is said, and a failure ends the build), or there
# is none: then there is no OUT.gpu.fatbin, and every `!` runs on the CPU
def ccg.end(r: Result<&1, &1, U32 & String, U32 & (String & String)>, +out: String) -> IO(Unit):
  match r:
    case Done{x}:
      do IO<Unit>:
        cc.fin(x)
        ccs(out)
    case Fail{e}:
      ccs(out)

# Where there is nvcc it builds the device's code alone, as
# OUT.gpu.fatbin, the file the binary loads on the card: the machine's
# code for each family of cards since 2016 (Pascal 61, Turing 75, Ampere
# 86, Ada 89), so the driver compiles nothing at a program's first run,
# and CUDA's portable code (PTX, 52) for any other card, which the
# driver compiles there. The families are compiled at once (--threads
# 0). --fmad=false: no multiply joined to an add on the device either.
def ccg.nvcc(r: Result<&1, &1, U32 & String, U32 & (String & String)>, +out: String) -> IO(Unit):
  IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, Unit,
    Process.run("nvcc", ["--threads", "0", "-O3", "-w", "--fmad=false", "-Wno-deprecated-gpu-targets", "-fatbin",
      "-gencode", "arch=compute_61,code=sm_61", "-gencode", "arch=compute_75,code=sm_75", "-gencode", "arch=compute_86,code=sm_86", "-gencode", "arch=compute_89,code=sm_89",
      "-gencode", "arch=compute_52,code=compute_52", "-o", out ++ ".gpu.fatbin", out ++ ".gpu.cu"], "", 100000000, 600000),
    r2 => ccg.end(r2, out))

# (first, no file of an earlier build is left beside the binary)
def ccg(+out: String) -> IO(Unit):
  IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, Unit,
    Process.run("rm", ["-f", out ++ ".gpu.fatbin"], "", 1000000, 60000),
    r => ccg.nvcc(r, out))

# The key of the device's source: the binary and the device's file are
# two files, and the binary takes only the file built from the same
# source as itself (the kernel's name has the key: rt/gpu_tail.cu,
# rt/runtime.c). FNV-1a, 32 bits.
def key.go(s: String, +h: U32) -> U32:
  match s:
    case SNil{}:
      h
    case SCon{Chr{x}, t}:
      key.go(t, ((h .^. x : U32) * 16777619 : U32))

def key(s: String) -> String:
  "#define BB_KEY " ++ U32.show(key.go(s, 2166136261)) ++ "\n"

def names(ks: List<&2, Nat>, +dn: List<&2, String>) -> String:
  match ks:
    case Nil{}:
      ""
    case Con{k, r}:
      " " ++ E.strip(G.nm(dn, k)) ++ names(r, dn)

# say which defs called with a `!` the GPU lane does not take
def unfit.text(us: List<&2, Nat>, +dn: List<&2, String>) -> String:
  match us:
    case Nil{}:
      ""
    case Con{u, r}:
      " (not fit for the device:" ++ names(Con{u, r}, dn) ++ ")"

# and which of the defs they may call are not fit for the device
def note(cpu: List<&2, Nat>, unfit: List<&2, Nat>, +dn: List<&2, String>) -> IO(Unit):
  match cpu:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{k, r}:
      IO.print_err("bendbis: these ! calls run on the CPU, the GPU lane does not take their defs:" ++ names(Con{k, r}, dn) ++ unfit.text(unfit, dn))

def build3(nogpu: Bool, gpu: String, +out: String) -> IO(Unit):
  match nogpu:
    case True{}:
      cc(out)
    case False{}:
      do IO<Unit>:
        put(out ++ ".gpu.cu", gpu)
        ccg(out)

def build2(p: G.Plan, np: G.NPlan, rt: String, +bk: S.Book, +dn: List<&2, String>, +g: E.Glo, +k: Nat, +out: String) -> IO(Unit):
  match p np:
    case G.Plan{devs, pre, extra, +gpu, cpu, unfit} G.NPlan{nums, ntext}:
      do IO<Unit>:
        note(cpu, unfit, dn)
        put(out ++ ".c", K.program(rt, bk, dn, g, k, is.io(V.eval(V.bt.of(bk), Nil{}, def.ty(List.get(&2, S.Def, bk, k))), k.of(g, "IO")), devs, key(gpu) ++ pre, ntext ++ extra, nums))
        build3(String.is_empty(gpu), key(gpu) ++ gpu, out)

def build(+bk: S.Book, +dn: List<&2, String>, +g: E.Glo, +k: Nat, +out: String, +home: String) -> IO(Unit):
  do IO<Unit>:
    rt : String <- cat(home ++ "/rt/runtime.c")
    gh : String <- cat(home ++ "/rt/gpu_head.cu")
    gt : String <- cat(home ++ "/rt/gpu_tail.cu")
    build2(G.plan(bk, dn, g, k, gh, gt), G.nplan(bk, dn, g, k), rt, bk, dn, g, k, out)

# What is asked: mode 1 run, 2 check only, 3 build out, 4 check and then
# have the kernel recheck every def not taken on trust (--verdict).
type Ask is Data:
  Ask{+mode: Nat, +out: String, +home: String}

def done(ok: Bool, a: Ask, fs: List<&2, String>, todo: Nat, perr: Nat, +bk: S.Book, dn: List<&2, String>, +g: E.Glo) -> IO(Unit):
  match ok a:
    case False{} b:
      fail(fs, todo, perr)
    case True{} Ask{2n, out, home}:
      IO.print("ALL PROOFS CHECK\nUse --verdict for mathematical validity.")
    case True{} Ask{4n, out, home}:
      IO.print("ALL PROOFS CHECK")
    case True{} Ask{3n, out, home}:
      build(bk, dn, g, k.of(g, "main"), out, home)
    case True{} Ask{m, out, home}:
      run.if(Nat.is_lt(k.of(g, "main"), 900000n), V.bt.of(bk), k.of(g, "main"), g)

def go3(a: Ask, +fs: List<&2, String>, +todo: Nat, +perr: Nat, bk: S.Book, dn: List<&2, String>, g: E.Glo) -> IO(Unit):
  done(Bool.and(List.is_empty(&2, String, fs), Bool.and(Nat.is_eq(todo, 0n), Nat.is_eq(perr, 0n))), a, fs, todo, perr, bk, dn, g)

def naff(ds: List<&2, S.Def>, ns: List<&2, String>) -> List<&2, String>:
  match ds ns:
    case Con{S.Def{T, v}, dr} Con{+n, nr}:
      List.append(&2, String, Bool.pick(List<&2, String>, S.affine(v), Nil{}, [E.strip(n) ++ " (a variable is used more than its quantity allows)"]), naff(dr, nr))
    case a b:
      Nil{}

# the defs whose live part is not affine by Spec.affine. Not asked of a
# program yet: a match here binds the variables before its scrutinee once,
# above its branches, and Spec.affine counts each branch that uses one.
def nrun.one(aff: Bool, shr: Bool, +n: String) -> List<&2, String>:
  match aff shr:
    case False{} s:
      [E.strip(n) ++ " (a variable is used more than its quantity allows)"]
    case True{} False{}:
      [E.strip(n) ++ " (a call of itself that does not shrink)"]
    case True{} True{}:
      Nil{}

# the defs whose live part is not affine, or whose calls of themselves do not shrink
def nrun(ds: List<&2, S.Def>, ns: List<&2, String>, +k: Nat, +tr: List<&2, Nat>) -> List<&2, String>:
  match ds ns:
    case Con{S.Def{T, +v}, dr} Con{n, nr}:
      List.append(&2, String, nrun.one(Bool.or(S.mem(tr, k), R.affine(v)), Bool.or(S.mem(tr, k), R.shrinking(k, v)), n), nrun(dr, nr, 1n+k, tr))
    case a b:
      Nil{}

# --verdict: the kernel's word (Kernel.bend). Every body of the book must
# be closed, and each def not taken on trust must pass the kernel's rules:
# then each of those is typed in the book (proof/Sound.bend: def.ty,
# def.tm). What it refuses is named, with which of the three it refused
# (the type, the body, closed).
def kn.say(a: Bool, b: Bool, c: Bool, n: String) -> List<&2, String>:
  match a b c:
    case True{} True{} True{}:
      Nil{}
    case x y z:
      [E.strip(n) ++ " (the kernel refuses: type " ++ Bool.pick(String, x, "yes", "no") ++ ", body " ++ Bool.pick(String, y, "yes", "no") ++ ", closed " ++ Bool.pick(String, z, "yes", "no") ++ ")"]

def kn.one(on: Bool, +bk: S.Book, d: S.Def, n: String) -> List<&2, String>:
  match on d:
    case True{} S.Def{+A, +v}:
      kn.say(Kn.ok(Kn.tc(Kn.fuel(), bk, Kn.TC{[], A, S.T1()})), Kn.ok(Kn.tc(Kn.fuel(), bk, Kn.TC{[], v, A})), Kn.teq(S.shift(v, 0n, 1n), v), n)
    case False{} x:
      Nil{}

def kn.all(+bk: S.Book, ds: List<&2, S.Def>, ns: List<&2, String>, +k: Nat, +tr: List<&2, Nat>) -> List<&2, String>:
  match ds ns:
    case Con{d, dr} Con{n, nr}:
      List.append(&2, String, kn.one(Bool.not(S.mem(tr, k)), bk, d, n), kn.all(bk, dr, nr, 1n+k, tr))
    case a b:
      Nil{}

def kn.if(c: Bool, +bk: S.Book, dn: List<&2, String>, tr: List<&2, Nat>) -> List<&2, String>:
  match c:
    case True{}:
      List.append(&2, String, Bool.pick(List<&2, String>, Kn.closed(bk), Nil{}, ["the book (the kernel refuses: a def's body is not closed)"]), kn.all(bk, bk, dn, 0n, tr))
    case False{}:
      Nil{}

def ask.mode(a: Ask) -> Nat:
  match a:
    case Ask{m, out, home}:
      m

# the kernel is asked only of a book the rules accept
def go2c(+a: Ask, +fs: List<&2, String>, +bk: S.Book, +dn: List<&2, String>, g: E.Glo, todo: Nat, perr: Nat, tr: List<&2, Nat>) -> IO(Unit):
  go3(a, List.append(&2, String, fs, kn.if(Bool.and(Nat.is_eq(ask.mode(a), 4n), List.is_empty(&2, String, fs)), bk, dn, tr)), todo, perr, bk, dn, g)

def go2b(+a: Ask, fs: List<&2, String>, +bk: S.Book, +dn: List<&2, String>, g: E.Glo, todo: Nat, perr: Nat, +tr: List<&2, Nat>) -> IO(Unit):
  go2c(a, List.append(&2, String, fs, nrun(bk, dn, 0n, tr)), bk, dn, g, todo, perr, tr)

def go2(a: Ask, o: E.Out, +rs: List<&2, C.DR>, perr: Nat) -> IO(Unit):
  match o:
    case E.Out{bk, +dn, g, todo, +tr}:
      go2b(a, fails(rs, dn, 0n, tr), C.fixed(rs, bk), dn, g, todo, perr, tr)

def out.bk(o: E.Out) -> S.Book:
  match o:
    case E.Out{bk, dn, g, todo, tr}:
      bk

def go1(a: Ask, +o: E.Out, perr: Nat) -> IO(Unit):
  go2(a, o, C.book(out.bk(o)), perr)

def go(a: Ask, base: String, st: LS) -> IO(Unit):
  match st:
    case LS{+mods, seen}:
      go1(a, E.elab(Con{E.Mod{E.FX{"", Nil{}, True{}}, P.parse(base)}, List.reverse(&2, E.Mod, mods)}), mods.errs(mods))

def start(a: Ask, file: String) -> IO(Unit):
  match a:
    case Ask{mode, out, +home}:
      do IO<Unit>:
        base : String <- cat(home ++ "/lib/Base.bend")
        st : LS <- load(100n, LF{norm(file), "", LS{Nil{}, Nil{}}}, home)
        go(Ask{mode, out, home}, base, st)

# The command line
# ----------------

def usage() -> IO(Unit):
  IO.print("usage: bendbis FILE.bend [--check-only | --verdict | -o OUT]\n       bendbis lower FILE.bend [--lib PATH]\n       bendbis lib")

def home.of(r: Result<&1, &1, U32 & String, String>, prog: String) -> String:
  match r:
    case Done{h}:
      h
    case Fail{e}:
      dir(prog) ++ "/.."

# FILE lowered, F64's definition imported by the path lib
def lower(file: String, lib: String) -> IO(Unit):
  do IO<Unit>:
    s : String <- cat(file)
    IO.write(L.text(s, lib))

# bendbis lower FILE --lib PATH: the lowered file imports F64's definition
# by PATH, as the caller spells it (where the caller puts what `bendbis
# lib` prints); a PATH upstream would not read as an import is refused
# here, before a file that cannot be read is written.
def lower.at(ok: Bool, file: String, lib: String) -> IO(Unit):
  match ok:
    case True{}:
      lower(file, lib)
    case False{}:
      do IO<Unit>:
        IO.print_err("bendbis lower: --lib takes an import path upstream reads: <path>.bend, the path of plain names (each starts with a letter or _, then letters, digits, _ and -), after ./, ../ or /\n")
        IO.exit(1)

# bendbis lib: F64's definition in plain Bend, as it is in lib/F64.bend
def lib(home: String) -> IO(Unit):
  do IO<Unit>:
    s : String <- cat(home ++ "/lib/F64.bend")
    IO.write(s)

def cmd0(lb: Bool, file: String, home: String) -> IO(Unit):
  match lb:
    case True{}:
      lib(home)
    case False{}:
      start(Ask{1n, "", home}, file)

def cmd4(low: Bool, file: String, +lb: String) -> IO(Unit):
  match low:
    case True{}:
      lower.at(P.imp.ok(lb), file, lb)
    case False{}:
      usage()

def cmd2v(verdict: Bool, file: String, home: String) -> IO(Unit):
  match verdict:
    case True{}:
      start(Ask{4n, "", home}, file)
    case False{}:
      usage()

def cmd2(check: Bool, +flag: String, file: String, home: String) -> IO(Unit):
  match check:
    case True{}:
      start(Ask{2n, "", home}, file)
    case False{}:
      cmd2v(String.eq(flag, "--verdict"), file, home)

def cmd3(o: Bool, file: String, out: String, home: String) -> IO(Unit):
  match o:
    case True{}:
      start(Ask{3n, out, home}, file)
    case False{}:
      usage()

def cmd1(low: Bool, +flag: String, file: String, home: String) -> IO(Unit):
  match low:
    case True{}:
      lower(flag, home ++ "/lib/F64.bend")
    case False{}:
      cmd2(String.eq(flag, "--check-only"), flag, file, home)

def cmd(args: List<String>, home: String) -> IO(Unit):
  match args:
    case Con{+file, Nil{}}:
      cmd0(String.eq(file, "lib"), file, home)
    case Con{+file, Con{+flag, Nil{}}}:
      cmd1(String.eq(file, "lower"), flag, file, home)
    case Con{file, Con{flag, Con{out, Nil{}}}}:
      cmd3(String.eq(flag, "-o"), file, out, home)
    case Con{file, Con{src, Con{flag, Con{+lb, Nil{}}}}}:
      cmd4(Bool.and(String.eq(file, "lower"), String.eq(flag, "--lib")), src, lb)
    case o:
      usage()

def main2(args: List<String>, env: Result<&1, &1, U32 & String, String>) -> IO(Unit):
  match args:
    case Nil{}:
      usage()
    case Con{prog, rest}:
      cmd(rest, home.of(env, prog))

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    env : Result<&1, &1, U32 & String, String> <- IO.get_env("BENDBIS_HOME")
    main2(args, env)


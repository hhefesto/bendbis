import Base
import ./Path.bend as Pa

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Build: `bendbis FILE -o BIN`, main.ts's cli_emit and cli_build for an
# output that is not C (no .c, .js, .cjs, .mjs or .bendtt, nor bendbis's
# development tables .book, .lays, .src): the C text written to
# TMP/bendbis-N/BIN's-name.c (upstream: a fresh os.tmpdir()/bend-XXXXXX),
# then `CC -std=c11 -O3 X.c -lpthread -lm [-lX11 -ldl] [-lasound] -o BIN`
# (BIN resolved against the working directory), then the directory removed.
# The C is upstream's byte for byte (the C lane's gate), so with the same
# clang the binary is the same file. What is not ported: cc_find's search
# (bendbis runs $CC, else clang, from PATH, and checks no version), the
# GPU build (a program with ! and a CUDA toolkit present is refused with
# a message, never built otherwise), macOS's Objective-C and Metal. A !
# program with no CUDA toolkit gets upstream's warning and the CPU build.
# The compiler's stdout and stderr are passed on after it ends (upstream
# lets it write to the terminal as it runs).

def env.or(r: Result<&1, &1, U32 & String, String>, d: String) -> String:
  match r:
    case Done{+v}:
      Bool.pick(String, String.is_empty(v), d, v)
    case Fail{e}:
      d

def env(name: String, d: String) -> IO(String):
  do IO<String>:
    r : Result<&1, &1, U32 & String, String> <- IO.get_env(name)
    return env.or(r, d)

def rnd.of(r: Result<&1, &1, U32 & String, U32>) -> U32:
  match r:
    case Done{v}:
      v
    case Fail{e}:
      0

# an output that names a binary (main.ts: !/\.(mjs|c?js|c|bendtt)$/; and
# not one of bendbis's development tables)
def is.bin(+p: String) -> Bool:
  Bool.not(Bool.or(String.ends_with(p, ".c"), Bool.or(String.ends_with(p, ".js"), Bool.or(String.ends_with(p, ".mjs"),
    Bool.or(String.ends_with(p, ".bendtt"), Bool.or(String.ends_with(p, ".book"), Bool.or(String.ends_with(p, ".lays"), String.ends_with(p, ".src"))))))))

# the libraries a CPU build links (Linux): X11's and libdl, ALSA's
def libs(+c: String) -> List<String>:
  List.append(&1, String, Bool.pick(List<String>, String.contains(c, "#include <X11/"), ["-lX11", "-ldl"], Nil{}),
    Bool.pick(List<String>, String.contains(c, "#include <alsa/"), ["-lasound"], Nil{}))

def chomp.go(s: String) -> String:
  match s:
    case SCon{Chr{10}, t}:
      t
    case s:
      s

# text to stderr as it is (IO.print_err ends a line itself)
def err.text(none: Bool, +e: String) -> IO(Unit):
  match none:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.print_err(String.reverse(chomp.go(String.reverse(e))))

def out.text(none: Bool, +o: String) -> IO(Unit):
  match none:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.write(o)

def say.three(+rc: U32, +o: String, +e: String) -> IO(U32):
  do IO<U32>:
    out.text(String.is_empty(o), o)
    err.text(String.is_empty(e), e)
    return rc

def say.two(+rc: U32, oe: String & String) -> IO(U32):
  (o, e) = oe
  say.three(rc, o, e)

def say.done(r: U32 & (String & String)) -> IO(U32):
  (rc, oe) = r
  say.two(rc, oe)

def say.fail(r: U32 & String) -> IO(U32):
  (n, m) = r
  do IO<U32>:
    IO.print_err("bendbis: cannot run the C compiler: " ++ m)
    return 127

# the compiler's output passed on; its exit code (127: it did not run)
def say.out(r: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(U32):
  match r:
    case Done{x}:
      say.done(x)
    case Fail{x}:
      say.fail(x)

def build.end(ok: Bool, +bin: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.exit(0)
    case False{}:
      IO.die(Unit, 1, "Error: clang failed to build " ++ bin)

def put.end(r: File & Result<&1, &1, U32 & String, Unit>) -> IO(Bool):
  (f, e) = r
  do IO<Bool>:
    File.close(f)
    return Result.is_done(&1, &1, U32 & String, Unit, e)

def put.on(r: Result<&1, &1, U32 & String, File>, t: String) -> IO(Bool):
  match r:
    case Done{f}:
      IO.bind(File & Result<&1, &1, U32 & String, Unit>, Bool, File.write(f, t), put.end)
    case Fail{e}:
      IO.pure(Bool, False{})

# writes t to p; whether it was written
def put(+p: String, t: String) -> IO(Bool):
  IO.bind(Result<&1, &1, U32 & String, File>, Bool, File.open(p, "w"), w => put.on(w, t))

def opened(r: Result<&1, &1, U32 & String, File>) -> IO(Bool):
  match r:
    case Done{f}:
      do IO<Bool>:
        File.close(f)
        return True{}
    case Fail{e}:
      IO.pure(Bool, False{})

# whether a CUDA toolkit is at d (main.ts: d/include/nvrtc.h)
def cuda.if(none: Bool, +d: String) -> IO(Bool):
  match none:
    case True{}:
      IO.pure(Bool, False{})
    case False{}:
      IO.bind(Result<&1, &1, U32 & String, File>, Bool, File.open(d ++ "/include/nvrtc.h", "r"), opened)

def cuda.at(+d: String) -> IO(Bool):
  cuda.if(String.is_empty(d), d)

def cuda.any() -> IO(Bool):
  do IO<Bool>:
    a : String <- env("CUDA_HOME", "")
    b : String <- env("CUDA_PATH", "")
    x : Bool <- cuda.at(a)
    y : Bool <- cuda.at(b)
    z : Bool <- cuda.at("/usr/local/cuda")
    w : Bool <- cuda.at("/opt/cuda")
    return Bool.or(x, Bool.or(y, Bool.or(z, w)))

def cc.run(+cc: String, +c: String, +bin: String, +shown: String, +dir: String, libs: List<String>) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run(cc, List.append(&1, String, ["-std=c11", "-O3", c, "-lpthread", "-lm"], List.append(&1, String, libs, ["-o", bin])), "", 1073741824, 4294967295)
    +rc : U32 <- say.out(r)
    rm : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("rm", ["-rf", dir], "", 65536, 600000)
    build.end(U32.is_eq(rc, 0), shown)

def cc.go(gpu: Bool, +cc: String, +c: String, +bin: String, +shown: String, +dir: String, libs: List<String>) -> IO(Unit):
  match gpu:
    case True{}:
      do IO<Unit>:
        rm : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("rm", ["-rf", dir], "", 65536, 600000)
        IO.die(Unit, 1, "bendbis: a GPU build (a program with ! and a CUDA toolkit present) is not ported; build the C (-o X.c) with upstream's flags")
    case False{}:
      cc.run(cc, c, bin, shown, dir, libs)

def bangs.go(uses: Bool, cuda: Bool, +cc: String, +c: String, +bin: String, +shown: String, +dir: String, libs: List<String>) -> IO(Unit):
  match uses cuda:
    case True{} False{}:
      do IO<Unit>:
        IO.print_err("bend: no CUDA toolkit (include/nvrtc.h under $CUDA_HOME, $CUDA_PATH, /usr/local/cuda or /opt/cuda), so ! runs on the CPU")
        cc.run(cc, c, bin, shown, dir, libs)
    case _ _:
      cc.go(Bool.and(uses, cuda), cc, c, bin, shown, dir, libs)

def written(ok: Bool, +cc: String, +c: String, +bin: String, +shown: String, +dir: String, +t: String) -> IO(Unit):
  match ok:
    case False{}:
      IO.die(Unit, 1, "bendbis: cannot write " ++ c)
    case True{}:
      do IO<Unit>:
        cuda : Bool <- cuda.any()
        bangs.go(Bool.not(String.contains(t, "\n#define BANGS 0\n")), cuda, cc, c, bin, shown, dir, libs(t))

# `-o BIN`: the C text t built into the binary at p
def bin.say(+p: String, +t: String) -> IO(Unit):
  do IO<Unit>:
    cwd : String <- env("PWD", "/")
    tmp : String <- env("TMPDIR", "/tmp")
    r : Result<&1, &1, U32 & String, U32> <- IO.random_u32()
    +dir : String = tmp ++ "/bendbis-" ++ U32.show(rnd.of(r))
    mk : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("mkdir", ["-p", dir], "", 65536, 600000)
    +c : String = dir ++ "/" ++ Pa.p.base(p) ++ ".c"
    ok : Bool <- put(c, t)
    cc : String <- env("CC", "clang")
    written(ok, cc, c, Pa.p.resolve(cwd, p), p, dir, t)

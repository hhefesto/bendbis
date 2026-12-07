#!/usr/bin/env bash
# mock.sh: the GPU lane's host side, run here with no card. Each program
# of this directory, of test/f32 and ana's matrix product on its small
# shapes is built by bendbis with nvcc (so its device file is the real
# one, OUT.gpu.fatbin), then run against mockcuda.c in the driver's
# place: the runtime opens it, starts it, loads the device file, asks
# for its kernel, copies tasks and arrays to it and back, as it would
# with a card; a launch there runs the tasks by the device's code built
# for this machine. A program agrees when every run below gives the
# answer of one core with the lane off:
#   the lane on, at the default lanes and at 4, from every thread: on
#     the mock, every `!` the lane takes, no round failed;
#   each call of the start failing in turn: no lane, said why, the CPU's
#     answer; with no card (cuInit: 100) nothing on stderr;
#   each call of a round failing in turn, at its first time and once it
#     has been made 1, 2, 3, 4, 5 and 7 times: the round is run here
#     instead (with arrays: the whole call, on the cells as it found
#     them; or, where it is the arrays read back that fail, at the end
#     of a call or when the host touches a chunk the device keeps, the
#     program stops and says so);
#   no array kept on the device (BENDBIS_GPU_KEEP=0), what is read back
#     put in fresh pages (=fresh), the card started at the first `!`
#     only (BENDBIS_GPU_EARLY=0), and a start that is not over when the
#     first `!` comes (MOCK_SLOW): every `!` on the mock, no round
#     failed; keep.bend's array (16 MB) must be one the device keeps;
#   another program's device file beside it, a file that is no device
#     file, no file, no driver: no lane, the CPU's answer.
# It does not run the device's code on a device: no number or answer
# here is a GPU's. Needs clang and nvcc on PATH (nix develop .#cuda).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bb="$here/../../bin/bendbis"
command -v nvcc >/dev/null 2>&1 || { echo "mock.sh: no nvcc on PATH (nix develop .#cuda): nothing run"; exit 2; }
out="$(mktemp -d)"; trap 'rm -rf "$out"' EXIT
export BENDBIS_MEM=2G BENDBIS_TIME=300 NIX_HARDENING_ENABLE=
mkdir -p "$out/lib"
clang -O1 -w -shared -fPIC -o "$out/lib/libcuda.so.1" "$here/mockcuda.c" -ldl || { echo "mock.sh: mockcuda.c did not build"; exit 2; }
# MOCK_MUT=grid|key|keep|thread|place|stale|snap|send: the runtime with
# one thing wrong (a launch one block short; the kernel's name without
# the source's key; after a failed round with arrays the round alone run
# again, on answers kept; the context made current only on the thread
# that started the card; an answer taken by its place in the expansion
# before, its words not compared; an array the device keeps left open
# here when a call ends; after a failed round the device's chunks read
# back as the rounds left them, not as the call found them; the host's
# chunks not sent where the device has others). Each must give DIFFER:
# the script then exits 1.
if [ -n "${MOCK_MUT:-}" ]; then
  mkdir -p "$out/home" && cp -r "$here/../../rt" "$here/../../lib" "$out/home/" || exit 2
  r="$out/home/rt/runtime.c"; t="$out/home/rt/gpu_tail.cu"; cp "$r" "$r.was"; cp "$t" "$t.was"
  case "$MOCK_MUT" in
    grid) sed -i 's|cu_launch(bb_kern, (n + 255) / 256,|cu_launch(bb_kern, n / 256,|' "$r" ;;
    key) sed -i 's|"bb_kernel_" BB_S1(BB_KEY)|"bb_kernel_0"|g' "$r"; sed -i 's|BB_K1(BB_KEY)(uint32_t n,|bb_kernel_0(uint32_t n,|' "$t" ;;
    keep) sed -i 's|if (up) { up = 0; g_none(); continue; }|up = 0;|' "$r" ;;
    place) sed -i 's|if (g_same(r, fid, a, na)) { g_wc++;|if (g_rec[r].fid == fid) { g_wc++;|' "$r" ;;
    stale) sed -i 's|if (mprotect(k->m + off, len, PROT_NONE)) { gs_back += len;|if (0) { gs_back += len;|' "$r" ;;
    snap) sed -i 's|ran ? k->snap : k->d|k->d|' "$r" ;;
    send) sed -i 's|if (!e) e = keep_runs(k, k->st, 0, keep_send);|if (!e \&\& !any) e = keep_runs(k, k->st, 0, keep_send);|' "$r" ;;
    thread) sed -i 's|return bb_gpu_init() \&\& cu_cur(bb_ctx) == 0;|return bb_gpu_init();|' "$r" ;;
    *) echo "mock.sh: no such mutant: $MOCK_MUT"; exit 2 ;;
  esac
  cmp -s "$r" "$r.was" && cmp -s "$t" "$t.was" && { echo "mock.sh: the mutant $MOCK_MUT changed nothing"; exit 2; }
  export BENDBIS_HOME="$out/home"
fi
# another program's device file, for the one that is not this binary's
mkdir -p "$out/other" && cp "$here/two.bend" "$here/pow2.bend" "$out/other/" && ( cd "$out/other" && "$bb" two.bend -o two > log 2>&1 && "$bb" pow2.bend -o pow2 >> log 2>&1 ) && [ -s "$out/other/two.gpu.fatbin" ] && [ -s "$out/other/pow2.gpu.fatbin" ] || { echo "mock.sh: no device file was built ($(head -c 300 "$out/other/log"))"; exit 2; }
one() {
  f="$1"; n="$(basename "$f" .bend)"; d="$out/$n"; mkdir -p "$d"; cp "$(dirname "$f")"/*.bend "$d/"; cd "$d"
  "$bb" "$n.bend" -o "$n" > bb.log 2>&1 || { echo "DIFFER  $n (bendbis did not build it: $(grep -v '^bendbis: these' bb.log | head -c 200))"; return; }
  [ -s "$n.gpu.fatbin" ] || { echo "agree   $n (no ! of it goes to the lane: no device file, nothing to run)"; return; }
  cp "$n" "$n.mock"             # (a copy of the binary, to change the device file beside it)
  cp "$n.gpu.fatbin" "$n.mock.gpu.fatbin"
  timeout 120 "./$n" --gpu off --threads 1 > want 2>/dev/null
  bad=""; runs=0
  # run NAME ENV.. -- ARGS..: the answer to NAME.out, stderr to NAME.err, the exit to NAME.rc
  run() { local k="$1"; shift; local e=(); while [ "$1" != -- ]; do e+=("$1"); shift; done; shift; env "${e[@]}" timeout 120 "./$n.mock" "$@" --gpu-stats > "$k.out" 2> "$k.err"; echo $? > "$k.rc"; runs=$((runs + 1)); }
  same() { cmp -s "$1.out" want || bad="$bad $1: answer differs;"; }
  stat() { grep '^gpu:' "$1.err" | tail -1; }
  on() { stat "$1" | sed -n 's/.*! calls on it \([0-9]*\),.*/\1/p'; }
  failed() { stat "$1" | sed -n 's/.*rounds the device failed \([0-9]*\);.*/\1/p'; }
  L="LD_LIBRARY_PATH=$out/lib"
  for w in "" "--gpu-lanes 4" "--threads 1"; do
    k="on$(echo "$w" | tr -d ' -')"; run "$k" "$L" -- $w; same "$k"
    stat "$k" | grep -q '^gpu: mock' || bad="$bad $k: not on the mock ($(stat "$k" | cut -c1-90));"
    [ "$(on "$k")" -ge 1 ] 2>/dev/null && [ "$(failed "$k")" = 0 ] || bad="$bad $k: ! calls on it $(on "$k"), rounds failed $(failed "$k");"
    grep -q '^gpu start:' "$k.err" || bad="$bad $k: no start line;"
    grep -q '^bendbis:' "$k.err" && bad="$bad $k: stderr says $(grep -m1 '^bendbis:' "$k.err" | cut -c1-80);"
  done
  for c in cuInit cuDeviceGet cuDevicePrimaryCtxRetain cuCtxSetCurrent cuModuleLoadData cuModuleGetFunction cuCtxSetLimit; do
    run "$c" "$L" "MOCK_FAIL=$c" --; same "$c"
    stat "$c" | grep -q "^gpu: none (.*$c" || { [ $c = cuModuleGetFunction ] && stat "$c" | grep -q "^gpu: none (.*not this binary's"; } || bad="$bad $c failing: stats say $(stat "$c" | cut -c1-90);"
    [ "$(on "$c")" = 0 ] || bad="$bad $c failing: ! calls on it $(on "$c");"
    if [ $c = cuInit ]; then grep -q '^bendbis:' "$c.err" && bad="$bad no card: stderr says it;"; else grep -q '^bendbis: no GPU lane' "$c.err" || bad="$bad $c failing: stderr does not say it;"; fi
  done
  # (a round's failure is made up for; that of reading the arrays back when the call is done is not: the program then stops and says so)
  dead() { [ "$(cat "$1.rc")" != 0 ] && grep -q 'its arrays could not be read back' "$1.err"; }
  kept="$(grep '^gpu arrays:' on.err | sed -n 's/.*kept on the device \([0-9]*\);.*/\1/p')"; kept="${kept:-0}"
  for c in cuMemAlloc cuMemcpyHtoD cuMemcpyDtoD cuLaunchKernel cuCtxSynchronize cuMemcpyDtoH; do
    # (the device copies to itself only what it keeps of an array from a call before: a program with none never asks it to)
    run "$c" "$L" "MOCK_FAIL=$c" --; same "$c"; [ "$(failed "$c")" -ge 1 ] 2>/dev/null || { [ $c = cuMemcpyDtoD ] && [ "$kept" = 0 ]; } || bad="$bad $c failing: rounds failed $(failed "$c");"
    # and failing only once it has been made 1, 2, 3, 4, 5 or 7 times: rounds before it were the device's
    for a in 1 2 3 4 5 7; do run "$c$a" "$L" "MOCK_FAIL=$c" "MOCK_AFTER=$a" --; { [ $c = cuMemcpyDtoH ] && dead "$c$a"; } || same "$c$a"; done
  done
  # the arrays not kept on the device, what is read back put in fresh pages, the card started at the first ! only, and a start that is not over at the first !
  for e in BENDBIS_GPU_KEEP=0 BENDBIS_GPU_KEEP=fresh BENDBIS_GPU_EARLY=0 MOCK_SLOW=30; do
    k="v${e%%=*}${e##*=}"; run "$k" "$L" "$e" --; same "$k"; [ "$(on "$k")" -ge 1 ] 2>/dev/null && [ "$(failed "$k")" = 0 ] || bad="$bad $e: ! calls on it $(on "$k"), rounds failed $(failed "$k");"
  done
  [ "$(grep '^gpu arrays:' vBENDBIS_GPU_KEEP0.err | sed -n 's/.*kept on the device \([0-9]*\);.*/\1/p')" = "" ] || [ "$(grep '^gpu arrays:' vBENDBIS_GPU_KEEP0.err | sed -n 's/.*kept on the device \([0-9]*\);.*/\1/p')" = 0 ] || bad="$bad BENDBIS_GPU_KEEP=0: an array was kept;"
  # keep.bend's array is one the device keeps, and the host reads chunks of it back at a touch
  if [ "$n" = keep ]; then
    [ "$kept" = 1 ] && [ "$(grep '^gpu arrays:' on.err | sed -n 's/.*at a touch here \([0-9]*\) chunks.*/\1/p')" -ge 4 ] 2>/dev/null || bad="$bad its array was not kept on the device ($(grep '^gpu arrays:' on.err));"
  fi
  o=two; [ "$n" = two ] && o=pow2; cp "$out/other/$o.gpu.fatbin" "$n.mock.gpu.fatbin"
  run other "$L" --; same other; stat other | grep -q "^gpu: none (.*not this binary's" || bad="$bad another program's device file: $(stat other | cut -c1-90);"
  head -c 4096 "$n.c" > "$n.mock.gpu.fatbin"; run junk "$L" --; same junk; stat junk | grep -q '^gpu: none (.*cuModuleLoadData' || bad="$bad a file that is no device file: $(stat junk | cut -c1-90);"
  rm -f "$n.mock.gpu.fatbin"; run nofile "$L" --; same nofile; stat nofile | grep -q '^gpu: none (no device file' || bad="$bad no device file: $(stat nofile | cut -c1-90);"
  cp "$n.gpu.fatbin" "$n.mock.gpu.fatbin"; run nodriver LD_LIBRARY_PATH= --; same nodriver; stat nodriver | grep -q '^gpu: none (no CUDA driver' || bad="$bad no driver: $(stat nodriver | cut -c1-90);"
  if [ -z "$bad" ]; then echo "agree   $n ($runs runs; on the mock: $(on on) ! calls, $(stat on | sed -n 's/.*; rounds \([0-9]*\), tasks \([0-9]*\),.*/\2 tasks in \1 rounds/p'))"; else echo "DIFFER  $n:$bad"; fi
}
export -f one; export bb out here
{ ls "$here"/*.bend "$here"/../f32/*.bend; echo "$here/../ana/gemm_f32_cases.bend"; } | xargs -P "$(nproc)" -I{} bash -c 'one {}' | sort > "$out/report"
cat "$out/report"
echo "== $(grep -c '^agree' "$out/report") agree, $(grep -c '^DIFFER' "$out/report") differ"
! grep -q '^DIFFER' "$out/report"

#!/usr/bin/env bash
# box.sh: run where there is an NVIDIA card (or, as a dry run, where there
# is none), in the directory bundle.sh made. For each program it builds
# the binary from the C and the device's file bendbis emitted (P.c,
# P.gpu.cu), runs it on the GPU lane, on every core, on one core and with
# the device's code on one core (--gpu sim), compares each answer with
# the one in the bundle (P.one: one core, on the machine that made the
# bundle; P.up: upstream bend's own binary there), and times the lanes:
# best wall time of 5 runs, of 3 where the first takes over 3 seconds, of
# that one where it takes over 10.
# It writes its report to stdout. A GPU time is given only where the
# run's own count (--gpu-stats) says the `!` was on the device and no
# round failed there; else the line says NO GPU.
#   NVFLAGS: more flags for nvcc (-I.. -L..), for a CUDA that is not installed whole
#   BOX_T: seconds a run may take (300)
#   BOX_APT: 1 to install clang with apt-get first, where it is missing
#   BOX_GPUFLAGS: for a dry run with no card, "--gpu sim": the GPU lane's runs are given it, and the report says so
#   BOX_ONLY: a pattern (grep -E) of the programs to run; BOX_CUDA_LIB: where libnvrtc is, for upstream's binary (/usr/local/cuda/lib64)
set -u
# (under nixpkgs' compiler wrapper, as on the machine that makes the bundle: let -march=native through, no hardening; nothing elsewhere)
export NIX_ENFORCE_NO_NATIVE=0 NIX_HARDENING_ENABLE=
cd "$(dirname "${BASH_SOURCE[0]}")"
T="${BOX_T:-300}"
t0=$(date +%s)
# (a shell function, upstream's binary under the bundle's loader, has its own timeout)
run() { if [ "$(type -t "$1")" = function ]; then "$@"; else timeout "$T" "$@"; fi; }
# BOX_APT=1, on a rented box: get clang, the compiler bendbis builds the host's C with (gcc does where that fails)
if [ "${BOX_APT:-}" = 1 ] && ! command -v clang >/dev/null 2>&1 && command -v apt-get >/dev/null 2>&1; then
  ( timeout 240 apt-get update -qq && DEBIAN_FRONTEND=noninteractive timeout 300 apt-get install -y -qq --no-install-recommends clang ) >/dev/null 2>&1
fi
host="$(command -v clang || command -v gcc || command -v cc)"
nv=0; command -v nvcc >/dev/null 2>&1 && nv=1
threads="$(nproc)"
gflags="${BOX_GPUFLAGS:-}"    # a dry run gives "--gpu sim" here: then the GPU lane's runs are that, and say so
# the cores this box may use: fewer than nproc where a container has a quota (then every run is given --threads)
cores="$threads"
if [ -r /sys/fs/cgroup/cpu.max ]; then
  read -r q per < /sys/fs/cgroup/cpu.max
  [ "$q" != max ] && [ "${per:-0}" -gt 0 ] && cores=$(( (q + per - 1) / per ))
elif [ -r /sys/fs/cgroup/cpu/cpu.cfs_quota_us ]; then
  q="$(cat /sys/fs/cgroup/cpu/cpu.cfs_quota_us)"; per="$(cat /sys/fs/cgroup/cpu/cpu.cfs_period_us)"
  [ "$q" -gt 0 ] && [ "$per" -gt 0 ] && cores=$(( (q + per - 1) / per ))
fi
[ "$cores" -lt 1 ] && cores=1
[ "$cores" -gt "$threads" ] && cores="$threads"
tf=""; [ "$cores" -lt "$threads" ] && tf="--threads $cores"

echo "== the box"
[ -n "$gflags" ] && echo "DRY RUN: the GPU lane's runs below are given $gflags; no number here is a GPU's"
echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "cpu: $(grep -m1 "model name" /proc/cpuinfo | cut -d: -f2 | sed "s/^ //"), $threads threads$([ -n "$tf" ] && echo ", of which this box may use $cores: every run below but the one-core ones is given $tf")"
echo "memory: $(free -g | awk 'NR==2 {print $2}') GB"
echo "card: $(nvidia-smi --query-gpu=name,driver_version,memory.total --format=csv,noheader 2>/dev/null || echo none)"
echo "host compiler: $("$host" --version | head -1)"
if [ $nv = 1 ]; then echo "nvcc: $(nvcc --version | grep -i release)"; else echo "nvcc: none (the device's file is built for the CPU: no device in the binaries)"; fi

progs="$(ls *.gpu.cu | sed 's/\.gpu\.cu$//' | grep -E "${BOX_ONLY:-.}")"   # BOX_ONLY: a pattern, to run some of the programs only
echo
hflags="-O3 -w -fno-stack-protector -fomit-frame-pointer -ftls-model=local-exec -ffp-contract=off -march=native -mtune=generic -mllvm -unroll-runtime -mllvm -unroll-max-count=32 -mllvm -unroll-threshold=2000 -mllvm -unroll-partial-threshold=2000"   # what bendbis gives clang (Main.bend)
echo "== building ($host -O3 and bendbis's other flags for P.c; $([ $nv = 1 ] && echo "nvcc -O3 --fmad=false" || echo "$host -x c") for P.gpu.cu)"
for p in $progs; do
  ok=built
  if [ $nv = 1 ]; then
    # as bendbis builds it where it finds nvcc: the binary is the host compiler's alone, and opens P.gpu.so at the first ! that goes to the lane
    { nvcc -O3 -w --fmad=false -Wno-deprecated-gpu-targets ${NVFLAGS:-} -shared -Xcompiler -fPIC -o "$p.gpu.so" "$p.gpu.cu" && "$host" $hflags -DBB_GPU_SO -o "$p" "$p.c" -lpthread -lm -ldl; } || ok=FAILED
  else
    { "$host" $hflags -c "$p.c" -o "$p.o" && "$host" $hflags -x c -c "$p.gpu.cu" -o "$p.gpu.o" && "$host" -o "$p" "$p.o" "$p.gpu.o" -lpthread -lm; } || ok=FAILED
  fi
  echo "$p: $ok"
done

# what --gpu-stats said of a run: "<card>|<! calls on the device>|<rounds that failed there>|<tasks>|<rounds>|<device ms>|<start ms>"
stat() {
  local l; l="$(grep '^gpu:' "$1" | tail -1)"
  echo "$(echo "$l" | sed -n 's/^gpu: \([^;]*\);.*/\1/p')|$(echo "$l" | sed -n 's/.*! calls on it \([0-9]*\),.*/\1/p')|$(echo "$l" | sed -n 's/.*rounds the device failed \([0-9]*\);.*/\1/p')|$(echo "$l" | sed -n 's/.*tasks \([0-9]*\),.*/\1/p')|$(echo "$l" | sed -n 's/.*; rounds \([0-9]*\),.*/\1/p')|$(echo "$l" | sed -n 's/.*; device \([0-9.]*\) ms.*/\1/p')|$(echo "$l" | sed -n 's/.*its start \([0-9.]*\) ms.*/\1/p')"
}
# the `!` of that run gave tasks to a device, and it ran every round of them
ongpu() {
  local s card on fail tasks; s="$(stat "$1")"; card="${s%%|*}"; on="$(echo "$s" | cut -d'|' -f2)"; fail="$(echo "$s" | cut -d'|' -f3)"; tasks="$(echo "$s" | cut -d'|' -f4)"
  [ -n "$card" ] && [ "$card" != none ] && [ "$card" != off ] && { [ "${card#sim}" = "$card" ] || [ -n "$gflags" ]; } && [ "${on:-0}" -ge 1 ] && [ "${fail:-1}" = 0 ] && [ "${tasks:-0}" -ge 1 ]
}
same() { [ "$1" = "$2" ] && echo same || echo "DIFFERS ($(echo "$1" | head -c 40 | tr '\n' ' '))"; }

echo
# one run of "$@": its answer to $p.out, its stderr to $p.err; prints its wall seconds
first() { { TIMEFORMAT=%R; time run "$@" > "$p.out" 2> "$p.err"; } 2>&1 | tail -1; }
# after a first run of $1 seconds, more runs of the rest: 5 in all, 3 where the first took over 3 s, that one alone over 10 s; prints "best seconds (runs)"
more() {
  local b="$1" n=5 i=2 s; shift
  awk -v s="$b" 'BEGIN { exit !(s > 3) }' && n=3
  awk -v s="$b" 'BEGIN { exit !(s > 10) }' && n=1
  while [ $i -le $n ]; do
    s="$( { TIMEFORMAT=%R; time run "$@" >/dev/null 2>&1; } 2>&1 | tail -1 )"
    b="$(awk -v a="$s" -v b="$b" 'BEGIN { print (a < b) ? a : b }')"
    i=$((i + 1))
  done
  echo "$b ($n)"
}

echo
echo "== each program: its answers against one core on the machine that made the bundle (P.one), then wall seconds, best of (runs):"
echo "==   GPU lane (P) | every core, $cores threads (P --gpu off) | one core (P --gpu off --threads 1) | the device's code on one core (P --gpu sim)"
allgpu=1
for p in $progs; do
  want="$(cat "$p.one")"
  pf="$(cat "$p.flags" 2>/dev/null)"    # P.flags: what this program's GPU lane is run with (fewer lanes, for a small tree)
  s1="$(first "./$p" --gpu off --threads 1)"; a1="$(same "$(cat "$p.out")" "$want")"; t1="$(more "$s1" "./$p" --gpu off --threads 1)"
  sa="$(first "./$p" --gpu off $tf)"; aa="$(same "$(cat "$p.out")" "$want")"; ta="$(more "$sa" "./$p" --gpu off $tf)"; echo "${t1%% *}" > "$p.t1"; echo "${ta%% *}" > "$p.ta"; rm -f "$p.tg"
  # the device's code on one core is not run where one core already took over 30 s
  if awk -v s="$s1" 'BEGIN { exit !(s > 30) }'; then as="not run"; ts="-"; else
    ss="$(first "./$p" --gpu sim)"; as="$(same "$(cat "$p.out")" "$want")"; ts="$(more "$ss" "./$p" --gpu sim)"
  fi
  sg="$(first "./$p" $gflags $pf $tf --gpu-stats)"; ag="$(same "$(cat "$p.out")" "$want")"; cp "$p.err" "$p.gerr"
  # a GPU lane's answer that differs is asked again with a lane's stack four times as deep (BENDBIS_GPU_STACK): an overrun there does not fault
  if [ "$ag" != same ]; then ag="$ag; with a 64 KB stack: $(same "$(BENDBIS_GPU_STACK=65536 run "./$p" $gflags $pf $tf 2>/dev/null)" "$want")"; fi
  if ongpu "$p.gerr"; then
    s="$(stat "$p.gerr")"
    tg="$(more "$sg" "./$p" $gflags $pf $tf)"; echo "${tg%% *}" > "$p.tg"
    order="$(awk -v g="${tg%% *}" -v a="${ta%% *}" -v o="${t1%% *}" 'BEGIN { print (g < a && a < o) ? "GPU < every core < one core" : (g < a) ? "GPU < every core, but every core is not under one core" : (a < o) ? "the GPU does not win: every core < GPU" : "the GPU does not win" }')"
    echo "$p: one core $a1; every core $aa; device's code on one core $as; GPU lane $ag, on $(echo "$s" | cut -d'|' -f1): $(echo "$s" | cut -d'|' -f4) tasks in $(echo "$s" | cut -d'|' -f5) rounds, $(echo "$s" | cut -d'|' -f2) ! calls$([ -n "$pf" ] && echo " (run with $pf)"); upstream's binary $(same "$(cat "$p.up")" "$want")$([ -f "$p.calc" ] && echo "; the calculus (Spec.bend's eval, P.calc) $(same "$(cat "$p.calc")" "$want")")"
    echo "$p: $tg | $ta | $t1 | $ts   [$order; of the GPU run, the device took $(echo "$s" | cut -d'|' -f6) ms and its start $(echo "$s" | cut -d'|' -f7) ms]"
  else
    allgpu=0
    echo "$p: one core $a1; every core $aa; device's code on one core $as; default run $ag, NO GPU: no task of its ! was run by a device ($(grep '^gpu:' "$p.gerr" | cut -c1-110)); upstream's binary $(same "$(cat "$p.up")" "$want")$([ -f "$p.calc" ] && echo "; the calculus (Spec.bend's eval, P.calc) $(same "$(cat "$p.calc")" "$want")")"
    echo "$p: NO GPU | $ta | $t1 | $ts"
  fi
done

echo
echo "== lanes: wall seconds of the GPU lane, best of (runs), by how many tasks a ! is expanded to (P --gpu-lanes N)"
for p in ${BOX_SWEEP:-tree_22 collatz_22}; do
  [ -x "./$p" ] || continue
  first "./$p" $gflags $tf --gpu-stats >/dev/null
  if ongpu "$p.err"; then
    for n in 256 1024 4096 16384 65536 262144 1048576; do
      sg="$(first "./$p" $gflags $tf --gpu-lanes $n --gpu-stats)"; s="$(stat "$p.err")"
      echo "$p, $n lanes: $(more "$sg" "./$p" $gflags $tf --gpu-lanes $n)   [$(same "$(cat "$p.out")" "$(cat "$p.one")"); device $(echo "$s" | cut -d'|' -f6) ms, $(echo "$s" | cut -d'|' -f4) tasks]"
    done
  else
    echo "$p: NO GPU"
  fi
done


# Upstream bend's own binaries of each program (P.upcpu, built with no
# CUDA, for the CPU lanes; P.upbin: built where the
# bundle was made, with CUDA's headers, so its `!` can run on a device;
# it is linked against that machine's libc, which the bundle brings in
# nixlib/), run here in the same three lanes; then bendbis's time over
# it. Upstream's runtime does not say where a `!` ran: its GPU lane is
# `+RTS --gpu on`, as it is by default where it finds a device.
if ls ./*.upbin >/dev/null 2>&1 && [ -x nixlib/ld-linux-x86-64.so.2 ]; then
  culib="${BOX_CUDA_LIB:-/usr/local/cuda/lib64}"
  up() { local b="$1"; shift; timeout "$T" ./nixlib/ld-linux-x86-64.so.2 --library-path "./nixlib:$culib:/usr/lib/x86_64-linux-gnu:/usr/lib64" "./$b" +RTS "$@"; }
  echo
  echo "== against upstream's binary on this box: wall seconds, best of (runs); bendbis's time / upstream's, under 1 where bendbis is the faster"
  echo "==   program: lane: bendbis | upstream | ratio | upstream's answer"
  won=0; lost=0; none=0
  cmp1() {   # lane name, bendbis's seconds, upstream's "seconds (runs)", upstream's answer
    if [ "$2" = - ] || [ -z "$2" ]; then none=$((none + 1)); echo "$p: $1: bendbis NO GPU | $3 | - | $4"; return; fi
    local r; r="$(awk -v b="$2" -v u="${3%% *}" 'BEGIN { if (u > 0) printf "%.2f", b / u; else print "-" }')"
    if awk -v b="$2" -v u="${3%% *}" 'BEGIN { exit !(b < u) }'; then won=$((won + 1)); r="$r won"; else lost=$((lost + 1)); r="$r LOST"; fi
    echo "$p: $1: $2 | $3 | $r | $4"
  }
  for p in $progs; do
    [ -x "./$p.upbin" ] || continue
    uc="$p.upbin"; [ -x "./$p.upcpu" ] && uc="$p.upcpu"   # the CPU lanes: upstream's binary built with no CUDA, where the bundle has it (it does not load CUDA's libraries at its start)
    want="$(cat "$p.one")"
    if [ -z "$gflags" ]; then up "$p.upbin" --gpu-build > "$p.ub" 2>&1; echo "$p: upstream --gpu-build: exit $? $(head -c 160 "$p.ub" | tr '\n' ' ')"; fi
    s="$(first up "$uc" --gpu off --threads 1)"; a="$(same "$(cat "$p.out")" "$want")"; cmp1 "one core" "$(cat "$p.t1" 2>/dev/null)" "$(more "$s" up "$uc" --gpu off --threads 1)" "$a"
    s="$(first up "$uc" --gpu off --threads "$cores")"; a="$(same "$(cat "$p.out")" "$want")"; cmp1 "every core" "$(cat "$p.ta" 2>/dev/null)" "$(more "$s" up "$uc" --gpu off --threads "$cores")" "$a"
    if [ -z "$gflags" ]; then
      s="$(first up "$p.upbin" --gpu on --threads "$cores")"; a="$(same "$(cat "$p.out")" "$want")"; cmp1 "GPU" "$(cat "$p.tg" 2>/dev/null)" "$(more "$s" up "$p.upbin" --gpu on --threads "$cores")" "$a$( [ -s "$p.err" ] && echo "; it said: $(head -c 120 "$p.err" | tr '\n' ' ')")"
    fi
  done
  echo "== rows where bendbis is under upstream: $won; over: $lost; with no GPU time of bendbis's: $none"
fi

echo "== done in $(( $(date +%s) - t0 )) seconds; $([ -n "$gflags" ] && echo "DRY RUN, no GPU: its lane was given $gflags" || { [ $allgpu = 1 ] && echo "every program's ! ran on the GPU" || echo "NO GPU for some program: see above"; })"

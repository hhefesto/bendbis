#!/usr/bin/env bash
# bundle.sh DIR: what goes to a machine with a card, made here. For each
# program of this directory, of test/ana and of test/f32 at each size
# below, DIR gets: its source (P.bend), what bendbis emits for it (P.c,
# the host's C; P.gpu.cu, the device's file), its answer on one core here
# (P.one: bendbis's binary, --gpu off --threads 1), upstream bend's own
# binaries of it (P.upcpu, built with no CUDA; P.upbin, with it) and its answer here (P.up); for the
# four programs of test/calc, also what the calculus's own machine
# answers (P.calc, by test/calc.sh) and, for two of them, the lanes their
# small trees are run with (P.flags); nixlib/, the libc upstream's
# binaries are linked against (they are built here; the box runs them
# under it); and box.sh, which builds and runs them there. Nothing else
# goes.
#   BUNDLE_CUDA_HOME: a directory with include/nvrtc.h and lib64/ (libcuda,
#   libnvrtc). With it upstream builds binaries whose `!` can run on a
#   device; without, upstream's `!` is the CPU's on the box too.
# Every process is under impl/lim.sh. Needs clang on PATH.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$here/../../.."
out="$(mkdir -p "$1" && cd "$1" && pwd)"
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
bb="$here/../../bin/bendbis"
lim="$here/../../lim.sh"
ch="${BUNDLE_CUDA_HOME:-}"
export BENDBIS_TIME=300
pack() { ( cd "$out" && tar czf bundle.tgz box.sh nixlib *.bend *.c *.gpu.cu *.one *.up *.upbin *.upcpu *.calc *.flags ); }
# BUNDLE_REUSE=1: keep what DIR already has of the programs, and only take box.sh again
if [ "${BUNDLE_REUSE:-}" = 1 ] && [ -f "$out/tree_8.one" ]; then
  cp "$here/box.sh" "$out/box.sh"
  pack
  echo "bundle: $out/bundle.tgz, $(du -k "$out/bundle.tgz" | cut -f1) KB, $(tar tzf "$out/bundle.tgz" | wc -l) files (programs kept, box.sh taken again)"
  exit 0
fi
# name|source|what main calls|what it calls at that size
sizes='
tree_8|tree|tree!(16n|tree!(8n
tree_12|tree|tree!(16n|tree!(12n
tree_16|tree|tree!(16n|tree!(16n
tree_20|tree|tree!(16n|tree!(20n
tree_22|tree|tree!(16n|tree!(22n
tree_24|tree|tree!(16n|tree!(24n
pow2_22|pow2|pow2!(22n|pow2!(22n
pow2_26|pow2|pow2!(22n|pow2!(26n
pow2_30|pow2|pow2!(22n|pow2!(30n
collatz_14|collatz|range!(18n|range!(14n
collatz_18|collatz|range!(18n|range!(18n
collatz_22|collatz|range!(18n|range!(22n
collatz_26|collatz|range!(18n|range!(26n
mix_7|mix|tri!(7n|tri!(7n
mix_10|mix|tri!(7n|tri!(10n
two|two|both(10n|both(10n
gemmf_256|../ana/gemm_f32|run(18n, 256, 6n, 4n)|run(18n, 256, 10n, 4n)
gemmf_512|../ana/gemm_f32|run(18n, 256, 6n, 4n)|run(20n, 512, 12n, 4n)
gemmf_1024|../ana/gemm_f32|run(18n, 256, 6n, 4n)|run(22n, 1024, 14n, 4n)
gemmf_2048|../ana/gemm_f32|run(18n, 256, 6n, 4n)|run(24n, 2048, 16n, 1n)
gemm_cases|../ana/gemm_f32_cases||
bang|../f32/bang||
'
one() {
  local p="$1" src="$2" from="$3" to="$4"
  # the size is the one call in main: nothing else of the source changes
  awk -v from="$from" -v to="$to" '{ i = from == "" ? 0 : index($0, from); if (i) $0 = substr($0, 1, i - 1) to substr($0, i + length(from)); print }' "$here/$src.bend" > "$out/$p.bend"
  grep -qF -- "$to" "$out/$p.bend" || { echo "$p: no $to in the source"; return 1; }
  # what it imports beside it (ana's Gemm.bend)
  for i in "$(dirname "$here/$src.bend")"/[A-Z]*.bend; do [ -f "$i" ] && [ ! -f "$out/$(basename "$i")" ] && cp "$i" "$out/"; done
  ( cd "$out" && "$bb" "$p.bend" -o "$p" 2>"$p.note" ) || { echo "$p: bendbis failed"; cat "$out/$p.note"; return 1; }
  "$lim" 300 "$out/$p" --gpu off --threads 1 > "$out/$p.one"
  # upstream's binaries: with no CUDA (P.upcpu, the CPU lanes' and the answer's), and with CUDA's headers where BUNDLE_CUDA_HOME has them (P.upbin; its build ends by running it, which needs the libraries found)
  ( cd "$out" && "$lim" 300 "$bend" "$p.bend" -o "$p.upcpu" > "$p.uplog" 2>&1 && "$lim" 300 "./$p.upcpu" +RTS --gpu off > "$p.up" ) || echo "upstream failed" > "$out/$p.up"
  if [ -n "$ch" ]; then ( cd "$out" && CUDA_HOME="$ch" LD_LIBRARY_PATH="$ch/lib64" "$lim" 300 "$bend" "$p.bend" -o "$p.upbin" >> "$p.uplog" 2>&1 ) || true; else cp "$out/$p.upcpu" "$out/$p.upbin" 2>/dev/null || true; fi
  rm -f "$out/$p" "$out/$p.o" "$out/$p.gpu.o" "$out/$p.gpu.so" "$out/$p.upbin.c" "$out/$p.upbin.gpu" "$out/$p.upcpu.c" "$out/$p.upcpu.gpu"
  echo "$p: one core here $(tr '\n' ' ' < "$out/$p.one" | head -c 80)| upstream here $(tr '\n' ' ' < "$out/$p.up" | head -c 80)| $(cmp -s "$out/$p.one" "$out/$p.up" && echo same || echo DIFFER) $(cat "$out/$p.note")"
}
export -f one; export here out bend bb lim ch
# the programs are built and run at once, as many as half the cores: the largest takes one core for a while
echo "$sizes" | grep . | xargs -P "$(( ($(nproc) + 1) / 2 ))" -d '\n' -I{} bash -c 'IFS="|" read -r a b c d <<< "$1"; one "$a" "$b" "$c" "$d"' _ {} | sort
# the programs small enough for the calculus's own machine: the same files, and its answer (P.calc), by test/calc.sh
for n in add sum walk pow2; do one "calc_$n" "../calc/$n" "" ""; done
"$here/../calc.sh" "$out"
# these two are small trees of sums: with the default lanes all of them is expanded on the host, so they go with four
echo "--gpu-lanes 4" > "$out/calc_pow2.flags"; echo "--gpu-lanes 4" > "$out/calc_sum.flags"
# the libc upstream's binaries are linked against, and its loader
mkdir -p "$out/nixlib"
g="$(dirname "$(ldd "$out/tree_8.upcpu" | awk '/libc\.so\.6/ { print $3 }')")"
for l in ld-linux-x86-64.so.2 libc.so.6 libm.so.6 libpthread.so.0 libdl.so.2 librt.so.1; do cp -L "$g/$l" "$out/nixlib/"; done
chmod u+w "$out"/nixlib/*
cp "$here/box.sh" "$out/box.sh"
pack
echo "bundle: $out/bundle.tgz, $(du -k "$out/bundle.tgz" | cut -f1) KB, $(tar tzf "$out/bundle.tgz" | wc -l) files; upstream's binaries $([ -n "$ch" ] && echo "built with CUDA's headers ($ch)" || echo "built with no CUDA: their ! is the CPU's")"

#!/usr/bin/env bash
# gate/native/gate.sh BENDBIS BEND OUT [SEEDS] [N]: the natives' gate
# (src/Native.bend). Gate.bend built three ways: by vanilla BEND (the defs'
# Bend code), by BENDBIS with BENDBIS_NATIVE=off (the same code, bendbis's
# C) and by BENDBIS with the natives. Each binary runs the 32 x 32 chosen
# pairs (seed 0) and N drawn pairs for each of seeds 1..SEEDS (default 16
# seeds of 100,000), the seeds P at a time (default: all cores but one);
# every output must be the same bytes as vanilla's. Then the mutants: the
# natives' C with one thing wrong each must differ somewhere.
#
# BENDBIS_BASE (the base.bend bendbis reads) is passed on; CC defaults to
# clang. Prints one line a check and "native gate: PASS" or "FAIL".
set -u
bb=$1; bend=$2; out=$3; S=${4:-16}; N=${5:-100000}
P=${P:-$(( $(nproc) - 1 ))}
CC=${CC:-clang}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"; out=$(cd "$out" && pwd)
fail=0
say() { echo "$*"; }
bad() { echo "FAIL: $*"; fail=1; }

cd "$here"
"$bend" Gate.bend -o "$out/van" > "$out/van.log" 2>&1 || bad "vanilla build ($out/van.log)"
BENDBIS_NATIVE=off "$bb" Gate.bend -o "$out/off.c" > "$out/off.log" 2>&1 || bad "bendbis off ($out/off.log)"
BENDBIS_NATIVE=show "$bb" Gate.bend -o "$out/on.c" > "$out/on.log" 2>&1 || bad "bendbis on ($out/on.log)"
for v in off on; do
  "$CC" -std=c11 -O3 "$out/$v.c" -lpthread -lm -o "$out/$v" > "$out/$v.cc" 2>&1 || bad "cc $v ($out/$v.cc)"
done
libs=$(grep -c ': yes, in ' "$out/on.log")
nats=$(grep -c 'bendbis native (src/Native.bend)' "$out/on.c")
say "libraries matched: $libs of 4; native bodies in the C: $nats"
say "natives applied: $(grep -o 'bendbis native (src/Native.bend): [^*]*' "$out/on.c" | sed 's/.*: //; s/ *$//' | sort | tr '\n' ',' | sed 's/,$//')"
[ "$libs" = 4 ] || bad "a library did not match (on.log)"

# the seeds, every binary, P at a time
run() { # BIN SEED -> OUT/BIN.SEED
  "$out/$1" "$2" "$N" > "$out/$1.$2"
}
export -f run; export out N
seq 0 "$S" | sed 's/^/van /; p; s/^van/off/; p; s/^off/on/' | xargs -P "$P" -L1 bash -c 'run "$0" "$1"'
lines=0
for s in $(seq 0 "$S"); do
  for v in off on; do
    cmp -s "$out/van.$s" "$out/$v.$s" || bad "seed $s: $v differs from vanilla ($(cmp "$out/van.$s" "$out/$v.$s" | head -1))"
  done
  lines=$(( lines + $(wc -l < "$out/van.$s") ))
done
say "pairs: $lines (vanilla = off = on)"

# mutants: the first match of each edit, in on.c
on=on; van=van
mut() { # ID SED-EXPR WHAT (of $on.c, against $van.0 and $van.1)
  sed "0,/$2/s//$3/" "$out/$on.c" > "$out/m$1.c"
  if cmp -s "$out/$on.c" "$out/m$1.c"; then bad "mutant $1: the edit matched nothing"; return; fi
  "$CC" -std=c11 -O3 "$out/m$1.c" -lpthread -lm -o "$out/m$1" > "$out/m$1.cc" 2>&1 || { bad "mutant $1: cc"; return; }
  "$out/m$1" 0 0 > "$out/m$1.0"; "$out/m$1" 1 "$N" > "$out/m$1.1"
  if cmp -s "$out/m$1.0" "$out/$van.0" && cmp -s "$out/m$1.1" "$out/$van.1"; then
    bad "mutant $1 ($4) survived"
  else
    say "mutant $1 ($4) killed: $(( $(cmp -l "$out/m$1.0" "$out/$van.0" 2>/dev/null | wc -l) + $(cmp -l "$out/m$1.1" "$out/$van.1" 2>/dev/null | wc -l) )) bytes differ"
  fi
}
mut 1 'z.u = 0x7FF8000000000000ull' 'z.u = 0xFFF8000000000000ull' "a NaN answer not canonical"
mut 2 'z.u = y.u | 0x0008000000000000ull' 'z.u = y.u' "Sse: the source's NaN not quieted"
mut 3 'o\[0\] = (u32)(x.d < y.d)' 'o[0] = (u32)(x.d <= y.d)' "lt as le"
mut 4 '__builtin_rint' '__builtin_round' "round: ties away from zero"
mut 5 'z.d = x.d \/ y.d;' 'z.d = x.d * (1.0 \/ y.d);' "div as a product by the reciprocal"
mut 6 'x.u = (u64)r0 << 32 | r1;' 'x.u = (u64)r1 << 32 | r0;' "lib/F64: the words swapped"
mut 7 'w.f = (float)x.d;' 'w.f = (float)x.d; w.u \&= ~1u;' "Float32.to_bits: the last bit lost"
mut 8 '  z.d = (double)(float)z.d;' '' "Float32.add: the answer not rounded to binary32"
mut 9 '  o\[1\] = (u32)z.u;' '  o[1] = (u32)z.u ^ 1;' "lib/F64: an answer's last bit flipped"


# The one-word number (bend-libm's word/f64.bend, LIB.W): GateW.bend the
# same three ways, on copies laid out as the checkouts are (this
# directory, bend-collections and bend-libm side by side). LIBS: where
# bend-collections and bend-libm are (default: beside bendbis's checkout);
# WORD: bend-libm's word/ (default LIBS/bend-libm/word). Skipped, and said
# so, where WORD/f64.bend is not there.
LIBS=${LIBS:-$here/../../..}
WORD=${WORD:-$LIBS/bend-libm/word}
if [ -f "$WORD/f64.bend" ]; then
  w=$out/w; math=bend-collections/src/math
  rm -rf "$w"; mkdir -p "$w/bendbis/gate/native" "$w/$math" "$w/bend-libm/word"
  cp -L "$LIBS/$math"/*.bend "$w/$math/"
  cp "$WORD/f64.bend" "$w/bend-libm/word/f64.bend"; cp "$here/GateW.bend" "$w/bendbis/gate/native/"
  cd "$w/bendbis/gate/native"
  "$bend" GateW.bend -o "$out/wvan" > "$out/wvan.log" 2>&1 || bad "word: vanilla build ($out/wvan.log)"
  BENDBIS_NATIVE=off "$bb" GateW.bend -o "$out/woff.c" > "$out/woff.log" 2>&1 || bad "word: bendbis off ($out/woff.log)"
  BENDBIS_NATIVE=show "$bb" GateW.bend -o "$out/won.c" > "$out/won.log" 2>&1 || bad "word: bendbis on ($out/won.log)"
  for v in woff won; do
    "$CC" -std=c11 -O3 "$out/$v.c" -lpthread -lm -o "$out/$v" > "$out/$v.cc" 2>&1 || bad "cc $v ($out/$v.cc)"
  done
  grep -q 'library bend-libm word f64: yes' "$out/won.log" || bad "word: the library did not match (won.log)"
  say "word natives applied: $(grep -o 'bendbis native (src/Native.bend): bend-libm word [^*]*' "$out/won.c" | sed 's/.*: bend-libm word //; s/ *$//' | sort | tr '\n' ',' | sed 's/,$//')"
  seq 0 "$S" | sed 's/^/wvan /; p; s/^wvan/woff/; p; s/^woff/won/' | xargs -P "$P" -L1 bash -c 'run "$0" "$1"'
  lines=0
  for s in $(seq 0 "$S"); do
    for v in woff won; do
      cmp -s "$out/wvan.$s" "$out/$v.$s" || bad "word, seed $s: $v differs from vanilla ($(cmp "$out/wvan.$s" "$out/$v.$s" | head -1))"
    done
    lines=$(( lines + $(wc -l < "$out/wvan.$s") ))
  done
  say "word pairs: $lines (vanilla = off = on)"
  on=won; van=wvan
  mut w1 't > 8192 ||' 't >= 8192 ||' "word: a tie rounded up, not to even"
  mut w2 'E + 776) << 52' 'E + 777) << 52' "word: the exponent one off"
  mut w3 's + 0x7FC000000000ull : 0x7FE000000000ull' 's + 0x7FC000000000ull : 0x7FC000000000ull' "word: a NaN made an infinity"
  mut w4 'c > 1286' 'c > 1287' "word: past the largest, not an infinity"
  mut w5 'r == 1ull << 38 ? s + (1ull << 38) : s' 's' "word: the carry into the least normal lost"
  mut w6 '(r0 \& 0xFFFFFFFFFFFFull) ^ 0x800000000000ull' '(r0 \& 0xFFFFFFFFFFFFull)' "word: neg the identity"
  # (in word_lo: the first unpacking of a word is word_hi's, which does not
  # read that bit, so the same edit there changes no answer)
  mut w7 'o\[0\] = (u32)(r0 << 14);' 'o[0] = (u32)((r0 \& ~1ull) << 14);' "word: the last bit of the fraction lost"
else
  say "word: skipped ($WORD/f64.bend is not there)"
fi

if [ $fail = 0 ]; then say "native gate: PASS"; else say "native gate: FAIL"; fi
exit $fail

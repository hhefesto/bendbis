#!/usr/bin/env bash
# obook.sh SRC OUTDIR: milestone 5's layer gate, upstream's side: a copy of
# upstream's bend2 (SRC, the pinned source's bend2 directory) in OUTDIR/bend2
# whose compile_book, given BEND_DUMP=PATH, writes its FL tables after
# file_book (gate/obook.ts: FL.srcs, FL.bangs, FL.sites) to PATH (and
# main_pure its source to BEND_DUMP3, gate/opure.ts), and
# stops there if BEND_DUMP_STOP is set. Deletes nothing; OUTDIR must be new.
set -u
src=$1; out=$2
[ -e "$out" ] && { echo "obook.sh: $out exists: name a new OUTDIR" >&2; exit 2; }
mkdir -p "$out" && cp -r "$src" "$out/bend2" && chmod -R u+w "$out/bend2"
here=$(cd "$(dirname "$0")" && pwd)
c=$out/bend2/comp.ts
n=$(grep -n '^  file_book(\["main", ...RUNTIME_ADTS\]);$' "$c" | cut -d: -f1)
[ -n "$n" ] || { echo "obook.sh: compile_book's file_book line not found" >&2; exit 2; }
sed -i "${n}r $here/obook.ts" "$c"
# main_pure's source, given BEND_DUMP3=PATH (gate/opure.ts), before its parse
m=$(grep -n '^  Bend.parse_book(b, "", \[...src, "def main() -> IO(Unit):\\n  "$' "$c" | cut -d: -f1)
[ -n "$m" ] || { echo "obook.sh: main_pure's parse_book line not found" >&2; exit 2; }
sed -i "$((m-1))r $here/opure.ts" "$c"

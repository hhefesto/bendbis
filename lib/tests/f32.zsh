#!/usr/bin/env zsh
# lib/tests/f32.zsh BEND N OUT: Base's F32 natives against SPEC.bend's s32
# operations (NATIVE32.bend's laws), as upstream's executors run them:
# f32.bend built by BEND (upstream bend) to C and to JS (run by nixpkgs's
# node, from this flake's inputs), each run on N (f32.bend's specials and
# N pseudo-random pairs a section, 3 sections, 8 operations a pair) into
# OUT/c.txt and OUT/js.txt; prints each one's "C checks, D differ", exit 1
# if any differs. OUT must be new: the gate overwrites nothing.
set -eu
bend=$1; n=$2; out=$3
[[ -e $out ]] && { print -u2 "f32.zsh: $out exists: name a new OUT"; exit 2 }
here=${0:A:h}
mkdir -p $out
(cd $here && $bend f32.bend -o $out/f32 && $bend f32.bend -o $out/f32.js)
node=$(nix build --inputs-from $here/../.. --no-link --print-out-paths nixpkgs#nodejs | tail -1)/bin/node
$out/f32 $n > $out/c.txt
# (f32.bend's recursion is as deep as N: JS's stack raised for it)
(ulimit -s unlimited; $node --stack-size=200000 $out/f32.js $n > $out/js.txt)
print "C:  $(tail -1 $out/c.txt)"
print "JS: $(tail -1 $out/js.txt)"
grep -q ' 0 differ$' <(tail -1 $out/c.txt) && grep -q ' 0 differ$' <(tail -1 $out/js.txt)

#!/usr/bin/env bash
# basechk.sh BENDBIS BASE.. : src/BaseChk.bend, the images of these
# base.bend files' checks (src/ImgH.bend), made by a built bendbis (any
# build: it checks each file as Base itself, base.check, never reading an
# image of a check). Then each must pass `bendbis basechk-check FILE` on the
# build that holds the new images: the check and the image, printed in
# full, the same. Writes the new src/BaseChk.bend beside this script's
# tree; deletes nothing.
set -eu
bb=$1; shift
here=$(cd "$(dirname "$0")/.." && pwd)
"$bb" +RTS --threads 1 -RTS basechk "$@" > "$here/src/BaseChk.bend.new"
if grep -q 'bendbis: no check' "$here/src/BaseChk.bend.new"; then
  echo "basechk.sh: a file did not load or check as Base" >&2
  exit 1
fi
mv "$here/src/BaseChk.bend.new" "$here/src/BaseChk.bend"
echo "wrote $here/src/BaseChk.bend ($(wc -c < "$here/src/BaseChk.bend") bytes); rebuild, then run basechk-check on each file"

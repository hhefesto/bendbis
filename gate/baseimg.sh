#!/usr/bin/env bash
# baseimg.sh BENDBIS BASE.. : src/BaseImg.bend, the images of these
# base.bend files (src/Img.bend), made by a built bendbis (any build: it
# reads each file as a file, with no image of it). Then each must pass
# `bendbis baseimg-check FILE` on the build that holds the new images:
# the image and the read, printed in full, the same. Writes the new
# src/BaseImg.bend beside this script's tree; deletes nothing.
set -eu
bb=$1; shift
here=$(cd "$(dirname "$0")/.." && pwd)
"$bb" +RTS --threads 1 -RTS baseimg "$@" > "$here/src/BaseImg.bend.new"
if grep -q 'bendbis: no image' "$here/src/BaseImg.bend.new"; then
  echo "baseimg.sh: a file's read is not of the shape an image rebuilds" >&2
  exit 1
fi
mv "$here/src/BaseImg.bend.new" "$here/src/BaseImg.bend"
echo "wrote $here/src/BaseImg.bend ($(wc -c < "$here/src/BaseImg.bend") bytes); rebuild, then run baseimg-check on each file"

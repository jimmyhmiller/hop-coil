#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export DYLD_LIBRARY_PATH="$PWD/out/js/hop/lib/hop/3.7.0"
export HOP_FAST_TRACE=1
check() {
    ./hop-fast "$1" -o "$work/prog" >"$work/build" 2>&1 || { cat "$work/build"; return 1; }
    node "$1" >"$work/expected"
    "$work/prog" - >"$work/got"
    diff -u "$work/expected" "$work/got"
    sed -n '/^hop-fast /p' "$work/build"
}
check tests/hop-fast.js
for rewrite in dense-fold iterator-fold slot-loop recurrence; do
    grep -qx "hop-fast $rewrite" "$work/build"
done
check "${COIL_JS:-../coil-js}/bench/js/squares.js"
grep -qx 'hop-fast dense-fold' "$work/build"
check tests/hop-iterator.js
grep -qx 'hop-fast invariant-fold' "$work/build"
check tests/hop-replace.js
check tests/hop-properties.js
check tests/hop-conversion.js
check tests/hop-words.js
test "$(grep -cx 'hop-fast last-value' "$work/build")" = 1
check tests/hop-packed.js
grep -qx 'hop-fast packed-loop' "$work/build"
tests/hop-nbody.py --compiler hop-fast

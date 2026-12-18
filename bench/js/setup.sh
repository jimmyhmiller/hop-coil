#!/bin/bash
# Build the Hop compiler and runtime in-place on Apple Silicon.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work="${1:-$root/out/js}"
mkdir -p "$work"
cd "$work"
fetch() {
    if [[ ! -d $1/.git ]]; then
        git init -q "$1"
        git -C "$1" fetch --depth 1 "https://github.com/manuel-serrano/$1.git" "$2"
        git -C "$1" checkout --detach FETCH_HEAD
    fi
    [[ $(git -C "$1" rev-parse HEAD) == "$2" ]] || {
        echo "Expected $1 revision $2 in $PWD" >&2
        exit 1
    }
}
fetch hop c18b366bbe459a385e4fcd9744ca7432ef68af18
fetch jsbench 7c8fc4e58d2a5c7980c207d302b1d1cb18308a5c
mkdir -p prefix
[[ -L prefix/lib ]] || ln -s ../hop/lib prefix/lib
cd hop
for patch in "$root"/src/hopc/*.patch; do
    if ! git apply --reverse --check "$patch" 2>/dev/null; then
        git apply "$patch"
        # Hop's build does not track changes to inline exports in its heaps.
        rm -f lib/hop/3.7.0/{js2scheme,hopscript,nodejs}.heap
    fi
done
./configure --prefix="$PWD/../prefix" --disable-doc
# Bigloo inlines class field offsets across the js2scheme modules.
# A new heap alone leaves older objects using the previous AST layout.
ast_stamp=js2scheme/o/.coil-ast
if [[ -e js2scheme/o/ast.o ]] && ! cmp -s js2scheme/ast.scm "$ast_stamp"; then
    make -C js2scheme clean
fi
export DYLD_LIBRARY_PATH="$PWD/lib/hop/3.7.0"
export LIBRARY_PATH="$DYLD_LIBRARY_PATH:/opt/homebrew/lib:/opt/homebrew/opt/libuv/lib:/opt/homebrew/opt/openssl@4/lib"
export CPATH=/opt/homebrew/opt/libuv/include:/opt/homebrew/include
make -j6 bindir libdir scheme2js hopscript share-afile
make -j6 -C hopscheme build
make -j6 -C http build
# Darwin requires the HTTP symbols to be resolved when linking the runtime.
make -j6 nodejs LDHOPOPTS=-lhttp_s_mt-3.7.0
cp js2scheme/ast.scm "$ast_stamp"
make -C "$root" build/hop-optimize build/read-hop
npm ci --prefix "$root" --ignore-scripts --no-audit --no-fund

#!/bin/bash
# Rebuild the pinned native Hopc toolchain without the Scheme-host patches.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
checkout="$root/out/js/hop"
revision=c18b366bbe459a385e4fcd9744ca7432ef68af18
work=${1:-"$root/out/js/bigloo-study/stock"}
if [[ -e "$work/hop" || -e "$work/prefix" ]]; then
    echo "Use a fresh build directory. Existing Hop build in $work" >&2
    exit 1
fi
git -C "$checkout" cat-file -e "$revision^{commit}"
mkdir -p "$work/hop" "$work/prefix"
work=$(cd "$work" && pwd)
# Use the pinned source without any working tree changes.
git -C "$checkout" archive "$revision" | tar -xf - -C "$work/hop"
cd "$work/hop"
ln -s ../hop/lib "$work/prefix/lib"
# The non-GMP branch in the native addon library needs the caller's env.
patch -p1 < "$root/src/hopc/napi.patch"
./configure --prefix="$work/prefix" --disable-doc
export DYLD_LIBRARY_PATH="$PWD/lib/hop/3.7.0"
export LIBRARY_PATH="$DYLD_LIBRARY_PATH:/opt/homebrew/lib:/opt/homebrew/opt/libuv/lib:/opt/homebrew/opt/openssl@4/lib"
export CPATH=/opt/homebrew/opt/libuv/include:/opt/homebrew/include
make -j6 bindir libdir scheme2js hopscript share-afile
make -j6 -C hopscheme build
make -j6 -C http build
# On macOS every Hop library must resolve its HTTP symbols at link time.
# Match the runtime for both the normal (_s, _u) and eval (_es, _eu)
# libraries. Mixing them can initialize two instances of Bigloo in one process.
make -j6 nodejs 'LDHOPOPTS=-lhttp$(subst _e,_,$(LIBSUFFIX))$(LIBSUFFIXTHREAD)-$(HOPRELEASE)'
./bin/hopc --version

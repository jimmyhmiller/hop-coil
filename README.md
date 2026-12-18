# Hop Coil

`hop-coil` uses Hopc to emit Scheme, adapts it in `src/hopc/coil/`, then links the program with the JS runtime and Scheme assembler from `../coil-js`. Set `COIL_JS` to use a different checkout. `hop-fast` uses Hopc’s Bigloo backend.

See the [setup and benchmark guide](bench/js/README.md) for dependencies. From this checkout on Apple Silicon macOS, run

```sh
bench/js/setup.sh
make -j4 js-aot
HOP_COIL_DUMP=out/forms ./hop-coil ../coil-js/bench/js/squares.js -o build/squares
build/squares -
```

`out/forms/hop.scm` contains Hopc’s output and `out/forms/program.scm` contains the adapted program. The patches and their pinned Hop revision live in `src/hopc/` and `bench/js/setup.sh`.

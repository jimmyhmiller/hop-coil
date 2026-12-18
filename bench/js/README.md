## HopC toolchain and benchmark fixtures

Run from the repository root on Apple Silicon macOS. The local build
uses Coil, Make, Xcode command line tools, Homebrew Bigloo 4.7b, libuv,
OpenSSL 4, PCRE2 with its 32-bit library, ada-url, ICU4C 73 or newer, Node 26.5.0, npm and Python 3.
Set `PCRE2_PREFIX`, `ADA_PREFIX` and `ICU_PREFIX` if those libraries are installed outside
the default Homebrew paths.

```sh
bench/js/setup.sh
make -j4 js-aot
HOP_COIL_DUMP=out/forms ./hop-coil ../coil-js/bench/js/squares.js -o build/squares
build/squares -                    # 91620376576
otool -L build/squares
tests/hop-coil.sh
```

Setup fetches pinned Hop and jsbench revisions, applies the patches in
`src/hopc`, builds Hop under `out/js` and installs the pinned Acorn dependency. System libraries must already be installed.
The first argument to the executable serves as the script name, so
`./program - 10` gives the script the same numeric argument as
`node program.js 10`.

## Compilation

1. [hop-coil](../../hop-coil) checks early syntax errors with the pinned
   Acorn parser and passes the input to Hopc with `-s` and the Scheme host
   option to stop after emitting Scheme. The patches preserve operations
   such as class construction that would otherwise depend on Hop's object
   layout or Bigloo macros.
2. Bigloo reads these forms at build time. The [adapter](../../src/hopc/coil/lower.cjs)
   runs under Node and consumes the serialized Scheme forms. It translates
   the dialect, resolves lexical bindings and emits calls to Scheme
   primitives for JavaScript operations. Unsupported forms fail compilation.
3. [scheme-aot](../../../coil-js/scheme-aot) compiles the adapted Scheme into ARM64
   assembly and links it with the Coil Scheme runtime, JavaScript primitives
   PCRE2 and ICU. The executable runs independently of Node, Hop and Bigloo.
   Its dynamic dependencies on this Mac include libada, libicuuc, CoreFoundation, libc++ and libSystem.

With `HOP_COIL_DUMP` set as above, inspect `out/forms/hop.scm` for Hopc's
output and `out/forms/program.scm` for the Coil compiler input. Recompile
the saved Scheme with the following command.

```sh
../coil-js/scheme-aot --with-js-runtime out/forms/program.scm -o build/squares
```

Use `--module` to select the ECMAScript module goal for a `.js` entry
point. A `.mjs` file selects that goal automatically. For other files the
driver tries script syntax first, unless `--script` forces the script goal.

```sh
HOP_COIL_DUMP=out/modules ./hop-coil --module ../coil-js/tests/shared/module-cycles.js -o build/cycles
build/cycles
```

[The linker](../../src/hopc/coil/modules.cjs) resolves relative file
requests and passes each JavaScript unit to Hopc. The dump includes
`hop.scm`, `module-<id>.scm`, `graph.json` and the linked `program.scm`.
Imports refer to live bindings. The runtime tracks dependency cycles,
top-level await and repeated imports of both successful and failed modules.
An optional `--module --prelude harness.js` evaluates a script in the
global environment before evaluating the graph.

Dynamic import is limited to files discoverable at build time. The guest
computes the specifier and options at runtime. An uncompiled target rejects
the promise. JSON modules require a `type` attribute of `"json"`. The build
checks the grammar and the executable creates the exported value once.

`tests/hop-coil.sh` checks JavaScript fixtures against Node, repeats them
with `SCHEME_GC_STRESS=1` and compares all fields of every body in N-body
at steps 0, 1, 17 and 1,000. The host provides a subset of ECMAScript
and Node APIs. The workloads below exercise packaged library code with a
synchronous entry point. They do not test a Node module loader or server I/O.

## Object shapes and inline caches

[The runtime](../../../coil-js/src/runtime/objects.cc) shares shapes between
objects that have the same ordered property names and descriptor flags.
Values stay on the object. Adding a property follows a cached transition.
Changing a descriptor or deleting a property rebuilds the affected suffix
of the shape, so a later insertion preserves JavaScript enumeration order.
An object can grow beyond its inline slots without changing the slot
numbers on its shape.

For static names the AOT compiler emits guards and direct loads or
stores at each access site. A site can remember several receiver shapes.
Computed names use a shared cache with a key comparison. Negative lookups
also check the prototype chain. Cached additions must account for inherited
setters and read-only descriptors. A change to a watched method invalidates
its cached function even when the shape stays the same.

[Constructor analysis](../../src/hopc/coil/initializers.cjs) can combine
successive field additions to a fresh receiver into one allocation. It
follows simple helper calls while their results and effects can be proven.
The generated guards check the actual functions and the absence of
conflicting properties on both prototypes. If a guard fails, or a subclass
supplies a receiver, the original statements run in order. See the
[mutation tests](../../../coil-js/tests/shared/constructor-prefix.js) for examples.

[Counted array loops](../../src/hopc/coil/runs.cjs) can read consecutive
items from checked dense storage and append them to a destination. Each
step checks for holes, verifies any inlined callback and allows a write
only as its final action. On a miss the original loop resumes at the
first uncommitted item. The [array tests](../../../coil-js/tests/shared/array-runs.js)
cover getters, changing lengths, replacement methods and thrown callbacks.

The compiler can also group successive reads of ordinary fields using
[layout checks](../../src/hopc/coil/layouts.cjs). A guard must establish
the field positions and descriptor flags before the generated code can
use them. A combined string read and cursor update checks bounds and
method identity before it writes. The original expression handles a
changed prototype, getters and non-integer positions.

## Historical Bigloo comparison

The remaining sections describe the separate `hop-fast` compiler and
`bench/js/run.py`. Their results measure the Bigloo backend. The
application driver above always builds with `hop-coil`.

```sh
tests/hop-fast.sh
bench/js/run.py --runs 3 squares forofarr forofarrlarge fib42 bitwise incop assiginc n-body qsort
bench/js/run.py --fast-only --runs 1 --arg 1
bench/js/run.py --runs 3
```

### Bigloo compiler

Hopc outputs typed Bigloo Scheme with Hop runtime macros. The compiler hook
reads the serialized forms from a pipe or a temporary AST file. It rewrites
matching definitions and sends the resulting Scheme to Bigloo. There is no
dispatch on file paths or benchmark names. Set `HOP_FAST_TRACE=1` to see
which transformations fired. Unmatched code follows the ordinary Hop path.

* The Acorn pass in `src/hopc/coil/numeric.cjs` recognizes repeated calls to
  numeric loops over fixed-size arrays of objects. It generates arithmetic
  over a local array of doubles. The Scheme pass checks the call site,
  array shape, distinct object identities and writable numeric data
  descriptors. It copies results back after all iterations. On a failed
  guard the original loop runs. Aliases, strings and getters have tests.
* A pure recursive function with two decreasing unsigned arguments and a
  constant base case can use a bounded table of previously computed values.
* Dense numeric loops can compute products once. The runtime scales the sum
  by the repetition count only when the range of set bits proves every
  partial sum exact. Otherwise it repeats the original addition order.
* Integer array reductions guard the iterator descriptor, array density,
  element types and ranges. A loop that repeatedly assigns the result of
  the same pure reduction to a local can evaluate it once.
* A counted integer loop whose sole effect is an independent assignment
  can compute just the final iteration.
* Repeated increments and decrements can use one update when property
  cache hits establish the same writable data slot and the full range of
  intermediate integer results fits. A cache miss retains the original loop.

The patches in `src/hopc` address Hop's Darwin build, alignment of stack
pairs, repeated object coercions and BigInt arithmetic on non-GMP Bigloo.
Both Hop variants use these patches. The optimized build also disables
Bigloo's local-exit optimization because it changes results on this Mac.

### Measurement

The harness runs Node, Hopc `-Ox --safe`, and `hop-fast` on the same inputs.
Each CSV time is median wall seconds in fresh processes, including startup
and output. Compilation is excluded. For multiple trials the first run is
discarded and the launch order alternates. The harness compares nonempty
stdout split on whitespace, records failures and exits nonzero on any
failure. Logs, output and executables stay under `out/js/default` or
`out/js/scaled`. Use `--limit` to change the per-process timeout in seconds.
Use `--reuse-baseline` only when the Hop build and input are unchanged.

The suite includes the nine main workload groups defined in jsbench's
`BENCHMARKS.sh`, with duplicates removed, plus the local squares workload.
Select by group, stem or relative file name. The reduced run passes the
string `1` to each program. Several programs ignore or rescale this value.
Use the reduced run only for correctness checks.

### Limits

On this Mac the reduced suite exposed five cases that still need work.

| Workload | Observed result |
| --- | --- |
| `other/moment` | Bigloo aborts during compilation. Using `-O1` reaches a failed UTC assertion. |
| `proxy/crypto-proxy` | The benchmark throws during its decryption check. |
| `micro/arguments` | Hop stringifies a function as `[Function]`. Node prints the source. |
| `proxy/sieve-proxy` | Node prints a proxy wrapper around the array. Hop prints the array. |
| `class/go` | Neither engine prints a result, so the harness marks it unverified. |

Several successful benchmarks print only progress or a final value. The
separate regression tests check coercion counts, getters, custom iterators,
integer limits, BigInt operations and IEEE-754 rounding. The optimizer
targets specific shapes of generated Scheme and JavaScript.

### Default workload measurements

Apple M2 Max, three recorded trials after one warm-up per engine, December
2026. This selection includes the workloads targeted during development
and two broader checks. Other builds were running on the machine during
part of the measurement. Small differences should be treated as noise.

| Program | Node (s) | Hopc (s) | hop-fast (s) | Node time / hop-fast time |
| --- | ---: | ---: | ---: |
| `squares.js` | 0.109 | 0.167 | 0.056 | 1.96× |
| `shootout/n-body.js` | 0.097 | 0.397 | 0.092 | 1.05× |
| `bglstone/qsort.js` | 5.855 | 5.294 | 5.233 | 1.12× |
| `micro/incop.js` | 4.144 | 14.327 | 0.063 | 65.72× |
| `micro/forofarr.js` | 0.345 | 1.253 | 0.052 | 6.61× |
| `micro/forofarrlarge.js` | 0.816 | 2.074 | 0.059 | 13.83× |
| `micro/fib42.js` | 9.015 | 5.848 | 0.058 | 156.70× |
| `micro/assiginc.js` | 6.902 | 15.884 | 0.065 | 106.26× |
| `micro/bitwise.js` | 6.957 | 0.055 | 0.055 | 127.19× |

The N-body row was remeasured after adding packed loops with five recorded
trials. Its previous hop-fast time was 0.440 s. The fresh-process result
includes startup and has a smaller margin than the warmed result above.

A separate program printing one integer took 43.6 ms on Node, 55.5 ms on
Hopc and 55.8 ms on hop-fast over nine fresh launches after one warm-up.
Several optimized programs spend most of their time starting up.
The largest speedups come from eliminating redundant computation. They
do not measure the speed of a single recursive call or property write.

The reduced check matched Node stdout on 107 of 112 inputs, including
the local squares workload. The five exceptions are listed above.

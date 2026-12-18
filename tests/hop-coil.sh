#!/bin/bash
# Compare the full JS -> Hop Scheme -> Coil AOT path with Node, including
# a second run collecting at every allocation in the Scheme runtime.
set -euo pipefail
cd "$(dirname "$0")/.."
make -s js-aot
work=$(mktemp -d "${TMPDIR:-/tmp}/hop-coil-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
for file in "${COIL_JS:-../coil-js}"/tests/shared/*.js; do
    echo "Checking $file"
    node "$file" > "$work/expected"
    if [[ $file == */derived-fields.js || $file == */recursive-method.js || $file == */descriptor-cache.js || $file == */spread-cache.js || $file == */initial-fields.js || $file == */recursive-projections.js || $file == */packed-scans.js || $file == */callback-ranges.js || $file == */string-cursors.js || $file == */index-tables.js || $file == */selector-ordering.js || $file == */map-hits.js || $file == */math-methods.js || $file == */dense-stores.js || $file == */gather-loops.js || $file == */capture-lengths.js || $file == */string-array-loops.js || $file == */record-spread.js || $file == */tuple-patterns.js || $file == */local-records.js || $file == */columns.js || $file == */loop-reductions.js || $file == */getter-guards.js || $file == */append-loops.js || $file == */lexical-eval.js || $file == */array-from.js || $file == */ordering.js || $file == */scalar-loops.js || $file == */typed-visits.js || $file == */integer-views.js || $file == */typed-loops.js || $file == */source-factories.js || $file == */parse-integer.js || $file == */factory-calls.js || $file == */deletion.js || $file == */numeric.js || $file == */integers.js || $file == */integer-nests.js || $file == */field-units.js ||
          $file == */string-loops.js || $file == */char-equal.js || $file == */array-fill.js || $file == */visits.js ||
          $file == */class-allocation.js || $file == */early-return.js || $file == */cursor-loops.js || $file == */cursor-peek.js ||
          $file == */templates.js || $file == */paths.js ||
          $file == */string-maps.js || $file == */for-in.js || $file == */record-loops.js || $file == */computed-own.js ||
          $file == */early-choices.js || $file == */alternatives.js || $file == */extract.js ||
          $file == */array-runs.js || $file == */predicate-scan.js || $file == */constructor-prefix.js || $file == */string-spread.js || $file == */prefix-plans.js || $file == */method-prefix.js || $file == */method-guards.js || $file == */initial-shapes.js ||
          $file == */string-tests.js || $file == */layout-extension.js || $file == */regexp-constructor.js || $file == */regexp-prefix.js ]]; then
        HOP_COIL_TRACE=1 HOP_COIL_DUMP="$work" ./hop-coil "$file" -o "$work/program" 2>"$work/trace" || {
            cat "$work/trace" >&2
            exit 1
        }
        if [[ $file == */derived-fields.js ]]; then
            grep -Eq 'combined class initializers: [1-9]' "$work/trace"
            grep -q '%js-derived-worker ' "$work/program.scm"
        elif [[ $file == */descriptor-cache.js ]]; then
            grep -q '%js-descriptor ' "$work/program.scm"
        elif [[ $file == */recursive-method.js ]]; then
            grep -q '^recursive projections: h_40_weight ' "$work/trace"
            grep -q '^recursive projections: hBranch_2e_size' "$work/trace"
        elif [[ $file == */recursive-projections.js ]]; then
            grep -q '^recursive projections: h_40_costOf ' "$work/trace"
            grep -q '%js-projected-field/u ' "$work/program.scm"
            if grep -q '^recursive projections: h_40_count ' "$work/trace"; then exit 1; fi
        elif [[ $file == */packed-scans.js ]]; then
            grep -q '^packed number scan:' "$work/trace"
            grep -q '^(define (h_40_series .*%js-dense-prefix ' "$work/program.scm"
            grep -q '%js-fmin/u ' "$work/program.scm"
            grep -q '%js-fmax/u ' "$work/program.scm"
        elif [[ $file == */callback-ranges.js ]]; then
            grep -q '^integer callback loop: 1 captures' "$work/trace"
            grep -q '%fx-remainder/u ' "$work/program.scm"
        elif [[ $file == */string-cursors.js ]]; then
            grep -q '^string cursor: 2 loops, 0 fields, false append' "$work/trace"
            grep -q '^string cursor: .* 1 fields, true append' "$work/trace"
            grep -q '^string cursor: .* 2 fields, false append' "$work/trace"
        elif [[ $file == */index-tables.js ]]; then
            grep -q '%js-index-elements? ' "$work/program.scm"
            grep -q '^loop-carried loads:' "$work/trace"
        elif [[ $file == */selector-ordering.js ]]; then
            grep -q '^selector sort: .*orderBy' "$work/trace"
            grep -q '^selector sort: .*byNames' "$work/trace"
            if grep -q '^selector sort: .*observing' "$work/trace"; then exit 1; fi
        elif [[ $file == */map-hits.js ]]; then
            for name in get set has add; do
                grep -q "%js-map-$name " "$work/program.scm"
            done
        elif [[ $file == */math-methods.js ]]; then
            grep -q '(%inexact-fn ' "$work/program.scm"
        elif [[ $file == */dense-stores.js ]]; then
            grep -q 'typed scan: .*store-boolean' "$work/trace"
            grep -q 'typed scan: .*store-word' "$work/trace"
            grep -q 'typed scan: .*store-number' "$work/trace"
        elif [[ $file == */gather-loops.js ]]; then
            [[ $(grep -Ec 'typed scan: (append/copy|copy/append)' "$work/trace") -ge 2 ]]
        elif [[ $file == */capture-lengths.js ]]; then
            grep -Eq 'regexp capture lengths: [2-9]' "$work/trace"
            grep -Eq 'regexp capture strings: [1-9]' "$work/trace"
            grep -q '%js-capture/u ' "$work/program.scm"
        elif [[ $file == */string-array-loops.js ]]; then
            grep -q 'typed scan: strings' "$work/trace"
            grep -q '%js-string-elements? ' "$work/program.scm"
        elif [[ $file == */record-spread.js ]]; then
            grep -Eq 'local spread records: [1-9]' "$work/trace"
        elif [[ $file == */tuple-patterns.js ]]; then
            grep -Eq 'guarded tuple patterns: [1-9]' "$work/trace"
            grep -q '%js-plain-pattern? ' "$work/program.scm"
        elif [[ $file == */local-records.js ]]; then
            [[ $(grep -c 'typed scan: .*densef' "$work/trace") -eq 2 ]]
        elif [[ $file == */columns.js ]]; then
            [[ $(grep -cx 'typed scan: columns' "$work/trace") -ge 4 ]]
        elif [[ $file == */loop-reductions.js ]]; then
            grep -q 'typed scan: .*densef' "$work/trace"
        elif [[ $file == */append-loops.js ]]; then
            grep -qx 'typed scan: append' "$work/trace"
            grep -q 'typed scan: .*append/copy' "$work/trace"
            grep -q 'dense/append' "$work/trace"
            grep -q 'dense/8' "$work/trace"
        elif [[ $file == */string-maps.js ]]; then
            grep -qx 'string maps: 3' "$work/trace"
        elif [[ $file == */for-in.js ]]; then
            grep -q '%js-for-in-keys ' "$work/program.scm"
            grep -q '%js-for-in-next ' "$work/program.scm"
            grep -q '%js-get-enumerated ' "$work/program.scm"
            grep -q '%js-has-enumerated ' "$work/program.scm"
        elif [[ $file == */getter-guards.js ]]; then
            grep -Eq 'inline getters: [1-9]' "$work/trace"
            grep -q '%js-probe-method ' "$work/program.scm"
        elif [[ $file == */lexical-eval.js ]]; then
            grep -q '^lexical eval:' "$work/trace"
        elif [[ $file == */array-from.js ]]; then
            grep -q '^iterator length: Array.from' "$work/trace"
        elif [[ $file == */ordering.js ]]; then
            grep -qx 'numeric sort: #f 1' "$work/trace"
            grep -qx 'numeric sort: #f -1' "$work/trace"
            grep -qx 'numeric sort: "score" 1' "$work/trace"
            grep -qx 'numeric sort: "level" -1' "$work/trace"
            grep -q '(vector "score" -1 "id" 1)' "$work/program.scm"
        elif [[ $file == */scalar-loops.js ]]; then
            grep -Eq 'scalar loop: 3 variables,' "$work/trace"
        elif [[ $file == */typed-visits.js ]]; then
            grep -qx 'inline typed callback: reduce' "$work/trace"
            grep -qx 'inline typed callback: map' "$work/trace"
        elif [[ $file == */integer-views.js ]]; then
            grep -q 'typed scan:' "$work/trace"
            grep -q 'typed cursor:' "$work/trace"
            grep -q 'low word loads: .* reductions: 1' "$work/trace"
            grep -q 'scaled intermediates:' "$work/trace"
            grep -q '%js-u32-offset/u ' "$work/program.scm"
            grep -qx 'nested index bits: 32' "$work/trace"
            grep -qx 'nested index bits: 24' "$work/trace"
            for type in 8 16 32; do
                grep -q "%js-u$type-set!/u " "$work/program.scm"
                grep -q "%js-i$type-ref/u " "$work/program.scm"
                grep -q "%js-u$type-ref/u " "$work/program.scm"
            done
            grep -q '%js-clamp-f64/u ' "$work/program.scm"
        elif [[ $file == */typed-loops.js ]]; then
            grep -q 'typed loop:' "$work/trace"
            for type in f32 f64; do
                grep -q "%js-$type-ref/u " "$work/program.scm"
                grep -q "%js-$type-set!/u " "$work/program.scm"
            done
        elif [[ $file == */source-factories.js ]]; then
            grep -Eq 'precompiled JS sources: [1-9]' "$work/trace"
        elif [[ $file == */factory-calls.js ]]; then
            grep -Eq 'guarded direct calls: [1-9]' "$work/trace"
        elif [[ $file == */parse-integer.js ]]; then
            grep -q '%js-parse-int ' "$work/program.scm"
        elif [[ $file == */deletion.js ]]; then
            grep -q '%js-delete ' "$work/program.scm"
        elif [[ $file == */templates.js ]]; then
            grep -Eq 'string concatenations: [1-9]' "$work/trace"
        elif [[ $file == */paths.js ]]; then
            grep -Eq 'property paths: [1-9]' "$work/trace"
        elif [[ $file == */record-loops.js ]]; then
            grep -q 'promoted records: 1' "$work/trace"
            grep -Eq 'grouped field writes: [1-9]' "$work/trace"
            grep -Eq '%js-commit-fields [^ ]+ [^ ]+ 4 ' "$work/program.scm"
        elif [[ $file == */computed-own.js ]]; then
            grep -q 'shared own-property reads: 1' "$work/trace"
        elif [[ $file == */alternatives.js ]]; then
            grep -qx 'shared alternative tests: 1' "$work/trace"
        elif [[ $file == */extract.js ]]; then
            for method in slice substring substr; do
                grep -q "%js-string-$method " "$work/program.scm"
            done
        elif [[ $file == */early-choices.js ]]; then
            grep -qx 'split early returns: 1' "$work/trace"
        elif [[ $file == */array-runs.js ]]; then
            grep -qx 'array runs: 2' "$work/trace"
            grep -q '%js-probe-member ' "$work/program.scm"
            grep -q '%js-try-push ' "$work/program.scm"
        elif [[ $file == */predicate-scan.js ]]; then
            grep -qx 'predicate scans: 1' "$work/trace"
            grep -q '%js-reject-pattern .* regexp-guard #t' "$work/program.scm"
            grep -q '%js-reject-pattern .* regexp-guard #f' "$work/program.scm"
        elif [[ $file == */constructor-prefix.js ]]; then
            grep -Eq 'constructor prefixes: [1-9].*guarded functions: 2' "$work/trace"
            grep -q '%js-probe-shape ' "$work/program.scm"
        elif [[ $file == */string-spread.js ]]; then
            grep -q '%js-spread-first ' "$work/program.scm"
            grep -q '%js-spread-length ' "$work/program.scm"
        elif [[ $file == */spread-cache.js ]]; then
            grep -Eq 'cached record spreads: [1-9]' "$work/trace"
            grep -q '%js-define-name ' "$work/program.scm"
        elif [[ $file == */initial-fields.js ]]; then
            grep -Eq 'inline class allocations: [1-9]' "$work/trace"
        elif [[ $file == */initial-shapes.js ]]; then
            grep -Eq 'initial class shapes: [1-9]' "$work/trace"
        elif [[ $file == */method-guards.js ]]; then
            grep -qx 'method prefixes: 2 sites: 3' "$work/trace"
        elif [[ $file == */method-prefix.js ]]; then
            grep -qx 'method prefixes: 1 sites: 2' "$work/trace"
        elif [[ $file == */prefix-plans.js ]]; then
            grep -q '%js-reject-prefixes ' "$work/program.scm"
        elif [[ $file == */regexp-constructor.js ]]; then
            grep -q '%js-new-regexp ' "$work/program.scm"
        elif [[ $file == */regexp-prefix.js ]]; then
            grep -q '%js-exec-member ' "$work/program.scm"
            grep -q '%js-regexp-exec ' "$work/program.scm"
            grep -q '%js-regexp-test ' "$work/program.scm"
        elif [[ $file == */layout-extension.js ]]; then
            grep -q '%js-reserve-capacity ' "$work/program.scm"
            grep -qx 'extended layout: 4 to 8' "$work/trace"
        elif [[ $file == */string-tests.js ]]; then
            grep -q 'local escape:' "$work/trace"
            grep -Eq 'short string tests: [1-9][0-9]* switches, [1-9][0-9]* comparisons' "$work/trace"
        elif [[ $file == */cursor-peek.js ]]; then
            grep -qx 'string cursor loops: 1' "$work/trace"
            grep -q 'scan-test-' "$work/program.scm"
        elif [[ $file == */cursor-loops.js ]]; then
            grep -q 'string cursor loops: 1' "$work/trace"
        elif [[ $file == */early-return.js ]]; then
            grep -q 'split early returns: 1' "$work/trace"
        elif [[ $file == */class-allocation.js ]]; then
            grep -Eq 'class allocation: [1-9][0-9]* workers, [1-9][0-9]* delayed' "$work/trace"
        elif [[ $file == */visits.js ]]; then
            for method in map filter some every find findIndex forEach; do
                grep -qx "inline array callback: $method" "$work/trace"
            done
            grep -q '%js-visit-store ' "$work/program.scm"
        elif [[ $file == */array-fill.js ]]; then
            grep -q 'array fill: counted initialization' "$work/trace"
        elif [[ $file == */string-loops.js ]]; then
            grep -q 'counted string loop:' "$work/trace"
        elif [[ $file == */char-equal.js ]]; then
            grep -q 'character comparisons:' "$work/trace"
        elif [[ $file == */field-units.js ]]; then
            grep -Eq 'record operations: [1-9][0-9]* code units, [1-9][0-9]* integer updates' "$work/trace"
            grep -Eq '%js-field-unit [^ ]+ [^ ]+ 0 2 ' "$work/program.scm"
        elif [[ $file == */integer-nests.js ]]; then
            grep -q 'integer nest: 2 loops, 3 loads' "$work/trace"
            grep -q 'integer nest: 2 loops, 2 loads' "$work/trace"
        elif [[ $file == */integers.js ]]; then
            grep -q 'integer loop: 2 loads' "$work/trace"
        else
            grep -q 'numeric loop:' "$work/trace"
        fi
    else
        HOP_COIL_DUMP="$work" ./hop-coil "$file" -o "$work/program"
    fi
    test -s "$work/hop.scm"
    test -s "$work/program.scm"
    "$work/program" > "$work/got"
    diff -u "$work/expected" "$work/got"
    SCHEME_GC_STRESS=1 "$work/program" > "$work/stress"
    diff -u "$work/expected" "$work/stress"
done
# An unobserved rejection is fatal by default. A handler attached later
# in the same checkpoint must suppress its own rejection in either mode.
./hop-coil tests/hop-rejections.js -o "$work/program"
if env -u SCHEME_JS_UNHANDLED_REJECTIONS "$work/program" 2>"$work/errors"; then
    echo 'Expected an unhandled rejection to terminate the program' >&2
    exit 1
else
    test "$?" -eq 1
fi
grep -qx 'Uncaught unhandled' "$work/errors"
SCHEME_JS_UNHANDLED_REJECTIONS=warn SCHEME_GC_STRESS=1 "$work/program" 2>"$work/errors"
printf '%s\n' 'Unhandled promise rejection' | diff -u - "$work/errors"
# The Node CLI wraps .js files in a module. A script must expose
# its top-level var and function declarations on the global object.
node -e 'require("node:vm").runInThisContext(require("node:fs").readFileSync(process.argv[1],"utf8"))' \
    tests/hop-script.js >"$work/expected"
HOP_COIL_DUMP="$work" HOP_COIL_TRACE=1 ./hop-coil tests/hop-script.js -o "$work/program" 2>"$work/trace"
grep -q 'guarded script predicates:' "$work/trace"
grep -Eq 'typed scan: .*1/5' "$work/trace"
"$work/program" >"$work/got"
diff -u "$work/expected" "$work/got"
SCHEME_GC_STRESS=1 "$work/program" >"$work/stress"
diff -u "$work/expected" "$work/stress"
# SuperCall gets the superclass before computing the argument list.
# Node 26.5 performs these two operations in reverse order.
./hop-coil tests/hop-super-order.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
# A duplicate literal key keeps its original creation order after a
# leading spread. Node 26.5 moves it to the last definition.
./hop-coil tests/hop-spread-order.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
# ClassDefinitionEvaluation obtains the superclass prototype before any
# computed names. Node 26.5 evaluates those expressions in reverse order.
./hop-coil tests/hop-class-order.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
# GetValue retains a converted computed property name for PutValue.
# Older engines including Node 26.5 may perform ToPropertyKey twice.
./hop-coil tests/hop-update-key.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
# The opt-in host exposes realms sharing a single heap and job queue.
./hop-coil --script tests/hop-realms.js -o "$work/program"
SCHEME_JS_TEST262=1 "$work/program" >"$work/got"
grep -qx 'realm checks passed' "$work/got"
SCHEME_JS_TEST262=1 SCHEME_GC_STRESS=1 "$work/program" >"$work/stress"
diff -u "$work/got" "$work/stress"
# Node 26.5 sorts index-like namespace exports numerically. ECMA-262
# ModuleNamespaceCreate specifies UTF-16 code unit order for all names.
./hop-coil tests/hop-module-order.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
# Node 26.5 can report a sealed arguments object even while a hidden
# mapped index remains configurable. Check all own properties here.
./hop-coil tests/hop-mapped-seal.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
# Constructor ordering differs across engines for object inputs and
# oversized lengths. Assert the specified observable effects directly.
./hop-coil tests/hop-view-order.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
# ECMA-262 23.2.3.30 supplies two arguments for an auto-length
# subarray. Node 26.5 passes a third undefined argument in this case.
./hop-coil tests/hop-typed-species.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
# Node 26.5 has an older Promise.try and asyncDispose convention and
# lacks joint iteration. Check their specified behavior directly.
./hop-coil tests/hop-iterator-extras.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
# This allocation path is disabled when collecting at every allocation.
# The small versions in append-loops.js also run under stress.
node tests/hop-record-batch.js > "$work/expected"
HOP_COIL_DUMP="$work" ./hop-coil tests/hop-record-batch.js -o "$work/program"
grep -q '%js-try-old-literal ' "$work/program.scm"
"$work/program" > "$work/got"
diff -u "$work/expected" "$work/got"
# Check exact summation independently of Node versions that lack it.
./hop-coil tests/hop-math-precise.js -o "$work/program"
"$work/program"
SCHEME_GC_STRESS=1 "$work/program"
./hop-coil tests/hop-finalization.js -o "$work/program"
printf '%s\n' '220 true' 'first 0 false 5' 'cleanup 1,4' >"$work/expected"
SCHEME_GC_STRESS=1 "$work/program" >"$work/stress"
diff -u "$work/expected" "$work/stress"
tests/hop-nbody.py

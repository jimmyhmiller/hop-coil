#ifndef HOP_FAST_NUMERIC_H
#define HOP_FAST_NUMERIC_H
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

/* JS array storage is private to the worker. A read from the dense prefix
 * cannot invoke a getter. Do no coercion here: a miss restarts the original
 * function before any effects. The products round before the additions. */
static inline obj_t fast_fold(obj_t vec, uint32_t dense, uint32_t n,
                              uint32_t rounds, uint32_t square) {
    if (!rounds || !n) return DOUBLE_TO_REAL(0.0);
    if (dense != n || VECTOR_LENGTH(vec) < n) return BFALSE;
    double *terms = malloc(sizeof(double) * (size_t)n);
    if (!terms) return BFALSE;
    int lowest = 1024, highest = -1075;
    double sum = 0.0;
    for (uint32_t i = 0; i < n; ++i) {
        obj_t value = VECTOR_REF(vec, i);
        double x;
        if (REALP(value)) x = REAL_TO_DOUBLE(value);
        else if (INTEGERP(value)) x = (double)CINT(value);
        else { free(terms); return BFALSE; }
        double term = square ? x * x : x;
        terms[i] = term;
        sum += term;

        /* Bound every partial sum in units of the smallest set bit.
         * Include subnormals; reject infinities and NaNs for reassociation. */
        uint64_t bits;
        memcpy(&bits, &term, sizeof(bits));
        unsigned exp = (bits >> 52) & 2047;
        uint64_t frac = bits & ((UINT64_C(1) << 52) - 1);
        if (exp) frac |= UINT64_C(1) << 52;
        if (frac) {
            int unit = (exp ? (int)exp : 1) - 1075;
            int low = unit + __builtin_ctzll(frac);
            int high = unit + 63 - __builtin_clzll(frac);
            if (low < lowest) lowest = low;
            if (high > highest) highest = high;
        }
    }
    uint64_t count = (uint64_t)n * rounds;
    int growth = 64 - __builtin_clzll((count - 1) | UINT64_C(1));
    if (highest + growth <= 1023 && highest + growth - lowest < 53) {
        sum *= rounds;
    } else {
        /* Preserve source addition order when exactness is unproven. */
        for (uint32_t r = 1; r < rounds; ++r)
            for (uint32_t i = 0; i < n; ++i) sum += terms[i];
    }
    free(terms);
    return DOUBLE_TO_REAL(sum);
}
/* A signed 32-bit element bound and a 2^21 element limit make every
 * prefix exactly representable. Defer conversion to JS until the end. */
static inline obj_t fast_int_sum(obj_t vec, uint32_t dense, uint32_t n) {
    if (n != dense || n > (1u << 21) || VECTOR_LENGTH(vec) < n) return BFALSE;
    int64_t sum = 0;
    for (uint32_t i = 0; i < n; ++i) {
        obj_t x = VECTOR_REF(vec, i);
        if (!INTEGERP(x)) return BFALSE;
        int64_t v = CINT(x);
        if (v < INT32_MIN || v > INT32_MAX) return BFALSE;
        sum += v;
    }
    return BINT(sum);
}
#endif

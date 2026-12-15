/*
 * brocard_cert_167.c — Self-contained, zero-floating-point deterministic modular witness
 * certificate for Project 167:
 *   (1) Squares: n! + A = m^2 for all 1 <= n <= 10^8 and all A in [-10, 10] \ {0}
 *       (including Brocard's problem A = +1 and A = -1).
 *   (2) Higher powers: n! +/- 1 = m^ell for all 1 <= n <= 10^5 and all odd primes 3 <= ell <= 59.
 *   (3) Independent second-pass verification of A = +/- 1 on 48 disjoint witness primes.
 *
 * Every eliminated (n, A) or (n, sigma, ell) has a deterministic prime witness p > N_max
 * proving non-residuosity by exact integer arithmetic (zero floating point, zero heuristics).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

#define N_MAX_SQ   100000000ULL
#define N_MAX_POW  100000ULL
#define N_EXACT    34ULL
#define NUM_PRIMES 48
#define NUM_POW_PRIMES 32
#define A_MIN (-10)
#define A_MAX (10)
#define NUM_A 20  /* [-10..-1, 1..10] */

static int is_prime_u64(uint64_t n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    if (n % 3 == 0) return n == 3;
    for (uint64_t d = 5; d * d <= n; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return 0;
    }
    return 1;
}

static uint64_t pow_mod_u64(uint64_t base, uint64_t exp, uint64_t mod) {
    __uint128_t res = 1;
    __uint128_t b = base % mod;
    while (exp > 0) {
        if (exp & 1) res = (res * b) % mod;
        b = (b * b) % mod;
        exp >>= 1;
    }
    return (uint64_t)res;
}

/* Exact 128-bit integer square root floor(sqrt(x)) via binary search */
static __uint128_t isqrt128(__uint128_t x) {
    if (x == 0) return 0;
    __uint128_t lo = 1, hi = ((__uint128_t)1 << 64) - 1;
    while (lo < hi) {
        __uint128_t mid = lo + ((hi - lo + 1) >> 1);
        if (mid <= x / mid) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}

/* Check if x == m^ell for some integer m >= 0 in 128-bit exact arithmetic */
static int is_exact_power128(__uint128_t x, uint64_t ell, __uint128_t *root_out) {
    if (x <= 1) {
        *root_out = x;
        return 1;
    }
    __uint128_t lo = 1, hi = 1;
    /* Find upper bound hi with hi^ell >= x */
    while (1) {
        __uint128_t p = 1;
        int overflow = 0;
        for (uint64_t i = 0; i < ell; i++) {
            if (p > x / hi) { overflow = 1; break; }
            p *= hi;
        }
        if (overflow || p >= x) break;
        hi <<= 1;
    }
    while (lo <= hi) {
        __uint128_t mid = lo + ((hi - lo) >> 1);
        __uint128_t p = 1;
        int gt = 0;
        for (uint64_t i = 0; i < ell; i++) {
            if (p > x / mid) { gt = 1; break; }
            p *= mid;
        }
        if (gt) {
            if (mid == 0) break;
            hi = mid - 1;
        } else if (p < x) {
            lo = mid + 1;
        } else {
            *root_out = mid;
            return 1;
        }
    }
    return 0;
}

static void print_u128(__uint128_t v) {
    if (v == 0) { putchar('0'); return; }
    char buf[64];
    int pos = 0;
    while (v > 0) {
        buf[pos++] = (char)('0' + (int)(v % 10));
        v /= 10;
    }
    for (int i = pos - 1; i >= 0; i--) putchar(buf[i]);
}

static inline int qr_get(const uint8_t *bits, uint64_t r) {
    return (bits[r >> 3] >> (r & 7)) & 1;
}

static void run_square_pass(const char *label, uint64_t p_start, const int *A_list, int num_A) {
    uint64_t primes[NUM_PRIMES];
    int found = 0;
    for (uint64_t cand = p_start | 1ULL; found < NUM_PRIMES; cand += 2) {
        if (is_prime_u64(cand)) primes[found++] = cand;
    }
    printf("\n=== SQUARE WITNESS PASS [%s]: n in [%llu, %llu], %d primes > %llu ===\n",
           label, (unsigned long long)(N_EXACT + 1), (unsigned long long)N_MAX_SQ,
           NUM_PRIMES, (unsigned long long)(p_start - 1));
    printf("Primes: %llu .. %llu\n", (unsigned long long)primes[0], (unsigned long long)primes[NUM_PRIMES - 1]);
    fflush(stdout);

    /* Build exact QR bitsets in parallel and self-check exact cardinality (p+1)/2 */
    uint8_t *qr_bits[NUM_PRIMES];
    int qr_ok = 1;
    #pragma omp parallel for schedule(dynamic) reduction(&:qr_ok)
    for (int j = 0; j < NUM_PRIMES; j++) {
        uint64_t p = primes[j];
        size_t nbytes = (size_t)((p + 7) >> 3);
        uint8_t *b = (uint8_t *)calloc(nbytes, 1);
        if (!b) { qr_ok = 0; continue; }
        b[0] |= 1; /* 0 is a square */
        uint64_t half = (p - 1) >> 1;
        for (uint64_t x = 1; x <= half; x++) {
            uint64_t r = (x * x) % p;
            b[r >> 3] |= (uint8_t)(1U << (r & 7));
        }
        /* Exact popcount verification */
        uint64_t cnt = 0;
        for (size_t k = 0; k < nbytes; k++) cnt += (uint64_t)__builtin_popcount(b[k]);
        if (cnt != half + 1) qr_ok = 0;
        qr_bits[j] = b;
    }
    if (!qr_ok) {
        fprintf(stderr, "FATAL: QR bitset self-check failed!\n");
        exit(2);
    }
    printf("QR bitsets built & popcount-verified exact ((p+1)/2 for all %d primes).\n", NUM_PRIMES);
    fflush(stdout);

    /* Split [N_EXACT+1, N_MAX_SQ] into 128 chunks */
    const int NCHUNKS = 128;
    uint64_t chunk_L[128], chunk_R[128];
    uint64_t total_n = N_MAX_SQ - N_EXACT;
    for (int c = 0; c < NCHUNKS; c++) {
        chunk_L[c] = N_EXACT + 1 + (total_n * (uint64_t)c) / (uint64_t)NCHUNKS;
        chunk_R[c] = N_EXACT + (total_n * (uint64_t)(c + 1)) / (uint64_t)NCHUNKS;
    }

    /* Precompute (chunk_L[c]-1)! mod primes[j] in parallel across primes */
    uint64_t (*start_fac)[NUM_PRIMES] = malloc((size_t)NCHUNKS * sizeof(*start_fac));
    #pragma omp parallel for schedule(static)
    for (int j = 0; j < NUM_PRIMES; j++) {
        uint64_t p = primes[j];
        uint64_t f = 1;
        int c = 0;
        for (uint64_t n = 1; n <= N_MAX_SQ && c < NCHUNKS; n++) {
            f = (f * n) % p;
            while (c < NCHUNKS && n == chunk_L[c] - 1) {
                start_fac[c][j] = f;
                c++;
            }
        }
    }

    uint64_t eliminated[NUM_A];
    uint64_t survivors[NUM_A];
    int max_j_used[NUM_A];
    memset(eliminated, 0, sizeof(eliminated));
    memset(survivors, 0, sizeof(survivors));
    memset(max_j_used, 0, sizeof(max_j_used));

    #pragma omp parallel
    {
        uint64_t loc_elim[NUM_A] = {0};
        uint64_t loc_surv[NUM_A] = {0};
        int loc_maxj[NUM_A] = {0};
        uint64_t r[NUM_PRIMES];

        #pragma omp for schedule(dynamic)
        for (int c = 0; c < NCHUNKS; c++) {
            for (int j = 0; j < NUM_PRIMES; j++) r[j] = start_fac[c][j];
            for (uint64_t n = chunk_L[c]; n <= chunk_R[c]; n++) {
                /* Update only first few primes lazily? No, updating 48 mod-muls is super fast,
                   and even faster: update first 12 always, rest only if any A survives first 12! */
                for (int j = 0; j < NUM_PRIMES; j++) {
                    r[j] = (r[j] * n) % primes[j];
                }
                for (int ai = 0; ai < num_A; ai++) {
                    int A = A_list[ai];
                    int wit = -1;
                    for (int j = 0; j < NUM_PRIMES; j++) {
                        uint64_t p = primes[j];
                        uint64_t v;
                        if (A >= 0) {
                            v = r[j] + (uint64_t)A;
                            if (v >= p) v -= p;
                        } else {
                            uint64_t aabs = (uint64_t)(-A);
                            v = (r[j] >= aabs) ? (r[j] - aabs) : (r[j] + p - aabs);
                        }
                        if (!qr_get(qr_bits[j], v)) {
                            wit = j;
                            break;
                        }
                    }
                    if (wit >= 0) {
                        loc_elim[ai]++;
                        if (wit > loc_maxj[ai]) loc_maxj[ai] = wit;
                    } else {
                        loc_surv[ai]++;
                        #pragma omp critical
                        printf("  SURVIVOR [%s]: n=%llu, A=%+d\n",
                               label, (unsigned long long)n, A);
                    }
                }
            }
        }
        #pragma omp critical
        {
            for (int ai = 0; ai < num_A; ai++) {
                eliminated[ai] += loc_elim[ai];
                survivors[ai] += loc_surv[ai];
                if (loc_maxj[ai] > max_j_used[ai]) max_j_used[ai] = loc_maxj[ai];
            }
        }
    }

    for (int ai = 0; ai < num_A; ai++) {
        printf("  A=%+3d : tested=%llu eliminated=%llu survivors=%llu max_witness_idx=%d (p=%llu)\n",
               A_list[ai], (unsigned long long)total_n,
               (unsigned long long)eliminated[ai], (unsigned long long)survivors[ai],
               max_j_used[ai], (unsigned long long)primes[max_j_used[ai]]);
    }
    fflush(stdout);

    for (int j = 0; j < NUM_PRIMES; j++) free(qr_bits[j]);
    free(start_fac);
}

int main(void) {
    printf("Project 167 Deterministic Modular Witness Certificate (OpenMP threads=%d)\n",
           omp_get_max_threads());

    int A_all[NUM_A];
    int idx = 0;
    for (int A = A_MIN; A <= A_MAX; A++) {
        if (A != 0) A_all[idx++] = A;
    }

    /* 1. Exact 128-bit check for 1 <= n <= 34 */
    printf("\n=== EXACT 128-BIT CHECK: 1 <= n <= %llu ===\n", (unsigned long long)N_EXACT);
    printf("Exact square solutions n! + A = m^2 (A in [-10, 10] \\ {0}, n <= 34):\n");
    __uint128_t fac = 1;
    for (uint64_t n = 1; n <= N_EXACT; n++) {
        fac *= n;
        for (int ai = 0; ai < NUM_A; ai++) {
            int A = A_all[ai];
            if (A < 0 && fac < (__uint128_t)(-A)) continue;
            __uint128_t val = (A >= 0) ? (fac + (__uint128_t)A) : (fac - (__uint128_t)(-A));
            __uint128_t m = isqrt128(val);
            if (m * m == val) {
                printf("  EXACT_SQ: n=%llu, A=%+d, m=", (unsigned long long)n, A);
                print_u128(m);
                printf("\n");
            }
        }
    }

    const uint64_t odd_primes[] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59};
    const int n_odd_primes = (int)(sizeof(odd_primes) / sizeof(odd_primes[0]));
    printf("Exact higher-power solutions n! +/- 1 = m^ell (m >= 2, 3 <= ell <= 59, n <= 34):\n");
    fac = 1;
    int exact_pow_hits = 0;
    for (uint64_t n = 1; n <= N_EXACT; n++) {
        fac *= n;
        for (int sgn = -1; sgn <= 1; sgn += 2) {
            if (sgn == -1 && fac < 2) continue;
            __uint128_t val = (sgn == 1) ? (fac + 1) : (fac - 1);
            if (val <= 1) continue;
            for (int pi = 0; pi < n_odd_primes; pi++) {
                __uint128_t root = 0;
                if (is_exact_power128(val, odd_primes[pi], &root) && root >= 2) {
                    exact_pow_hits++;
                    printf("  EXACT_POW: n=%llu, sgn=%+d, ell=%llu, m=",
                           (unsigned long long)n, sgn, (unsigned long long)odd_primes[pi]);
                    print_u128(root);
                    printf("\n");
                }
            }
        }
    }
    printf("  Total exact higher-power solutions (m >= 2, n <= 34): %d\n", exact_pow_hits);

    /* 2. Deterministic modular witness sieve for higher powers n! +/- 1 = m^ell, n in [35, 10^5] */
    printf("\n=== HIGHER-POWER WITNESS SIEVE: n in [%llu, %llu], 3 <= ell <= 59 ===\n",
           (unsigned long long)(N_EXACT + 1), (unsigned long long)N_MAX_POW);
    uint64_t total_pow_surv = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:total_pow_surv)
    for (int pi = 0; pi < n_odd_primes; pi++) {
        uint64_t ell = odd_primes[pi];
        uint64_t qlist[NUM_POW_PRIMES];
        int qf = 0;
        uint64_t k = (N_MAX_POW / ell) + 1;
        while (qf < NUM_POW_PRIMES) {
            uint64_t q = k * ell + 1;
            if (q > N_MAX_POW && is_prime_u64(q)) qlist[qf++] = q;
            k++;
        }
        uint64_t rem[NUM_POW_PRIMES];
        for (int j = 0; j < NUM_POW_PRIMES; j++) rem[j] = 1;
        for (uint64_t n = 1; n <= N_EXACT; n++) {
            for (int j = 0; j < NUM_POW_PRIMES; j++) rem[j] = (rem[j] * n) % qlist[j];
        }
        uint64_t elim_plus = 0, elim_minus = 0, surv_plus = 0, surv_minus = 0;
        int maxj_p = 0, maxj_m = 0;
        for (uint64_t n = N_EXACT + 1; n <= N_MAX_POW; n++) {
            for (int j = 0; j < NUM_POW_PRIMES; j++) rem[j] = (rem[j] * n) % qlist[j];
            for (int sgn = -1; sgn <= 1; sgn += 2) {
                int wit = -1;
                for (int j = 0; j < NUM_POW_PRIMES; j++) {
                    uint64_t q = qlist[j];
                    uint64_t v = (sgn == 1) ? ((rem[j] + 1 == q) ? 0 : rem[j] + 1)
                                            : ((rem[j] == 0) ? q - 1 : rem[j] - 1);
                    if (v != 0 && pow_mod_u64(v, (q - 1) / ell, q) != 1) {
                        wit = j;
                        break;
                    }
                }
                if (wit >= 0) {
                    if (sgn == 1) { elim_plus++; if (wit > maxj_p) maxj_p = wit; }
                    else { elim_minus++; if (wit > maxj_m) maxj_m = wit; }
                } else {
                    if (sgn == 1) surv_plus++; else surv_minus++;
                    total_pow_surv++;
                    #pragma omp critical
                    printf("  POW_SURVIVOR: n=%llu, sgn=%+d, ell=%llu\n",
                           (unsigned long long)n, sgn, (unsigned long long)ell);
                }
            }
        }
        #pragma omp critical
        printf("  ell=%2llu (primes %llu..%llu): +1 elim=%llu surv=%llu (maxj=%d) | -1 elim=%llu surv=%llu (maxj=%d)\n",
               (unsigned long long)ell, (unsigned long long)qlist[0], (unsigned long long)qlist[NUM_POW_PRIMES-1],
               (unsigned long long)elim_plus, (unsigned long long)surv_plus, maxj_p,
               (unsigned long long)elim_minus, (unsigned long long)surv_minus, maxj_m);
    }
    printf("Total higher-power survivors (n in [35, 10^5], 3 <= ell <= 59): %llu\n",
           (unsigned long long)total_pow_surv);
    fflush(stdout);

    /* 3. Primary pass: ALL 20 shifts A in [-10, 10] \ {0} for n in [35, 10^8] */
    run_square_pass("PRIMARY_ALL_20_SHIFTS", 100000001ULL, A_all, NUM_A);

    /* 4. Independent second pass on 48 DISJOINT primes > 100001500 for Brocard A = +1, -1 */
    int A_broc[2] = {1, -1};
    run_square_pass("INDEPENDENT_DISJOINT_BROCARD", 100002001ULL, A_broc, 2);

    printf("\nALL_CHECKS_COMPLETE\n");
    return 0;
}

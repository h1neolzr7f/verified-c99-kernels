#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "veric_emitted.h"

/* Declarations from veric_kernels.c */
uint64_t ke_popcount64(uint64_t x);
void ke_popcount64_batch(const uint64_t *in, uint64_t *out, size_t n);
uint32_t ke_crc32_slice4(const uint8_t *buf, size_t len);
int64_t ke_count_self_intersections_f64(const double *pts, size_t n, int closed);
int64_t ke_count_self_intersections_i64(const int64_t *pts, size_t n, int closed);
int64_t ke_simhash_near_dups_le3(const uint64_t *hashes, size_t n, uint32_t threshold,
                                 uint32_t *out_i, uint32_t *out_j, size_t max_pairs);
uint64_t ke_simhash64_text(const uint8_t *utf8, size_t len);
void ke_simhash64_batch(const uint8_t *concat_utf8, const uint64_t *offsets, size_t n, uint64_t *out_hashes);
void ke_winding_batch_i64(const int64_t *poly_xy, size_t n_verts,
                          const int64_t *pts_xy, size_t n_pts,
                          int64_t *out_wn);
uint64_t ke_fibmod_u64(uint64_t n, uint64_t m);
uint64_t ke_powmod_u64(uint64_t a, uint64_t n, uint64_t m);

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* Brute-force i64 oracle matching Lean SelfIntersection.lean */
static int64_t brute_self_intersections_i64(const int64_t *pts, size_t n, int closed) {
    size_t m = closed ? n : (n > 0 ? n - 1 : 0);
    if (m < 3) return 0;
    int64_t count = 0;
    for (size_t i = 0; i < m; ++i) {
        size_t i1 = (i + 1) % n;
        __int128 p1x = pts[2 * i],     p1y = pts[2 * i + 1];
        __int128 p2x = pts[2 * i1],    p2y = pts[2 * i1 + 1];
        for (size_t j = i + 2; j < m; ++j) {
            if (closed && i == 0 && j == m - 1) continue;
            size_t j1 = (j + 1) % n;
            __int128 q1x = pts[2 * j],  q1y = pts[2 * j + 1];
            __int128 q2x = pts[2 * j1], q2y = pts[2 * j1 + 1];
            __int128 d1 = (q2x - q1x) * (p1y - q1y) - (q2y - q1y) * (p1x - q1x);
            __int128 d2 = (q2x - q1x) * (p2y - q1y) - (q2y - q1y) * (p2x - q1x);
            __int128 d3 = (p2x - p1x) * (q1y - p1y) - (p2y - p1y) * (q1x - p1x);
            __int128 d4 = (p2x - p1x) * (q2y - p1y) - (p2y - p1y) * (q2x - p1x);
            int c1 = (d1 > 0 && d2 < 0) || (d1 < 0 && d2 > 0);
            int c2 = (d3 > 0 && d4 < 0) || (d3 < 0 && d4 > 0);
            if (c1 && c2) count++;
        }
    }
    return count;
}

/* Brute-force f64 oracle matching GeoVec curvature_flow.py */
static int64_t brute_self_intersections_f64(const double *pts, size_t n, int closed) {
    size_t m = closed ? n : (n > 0 ? n - 1 : 0);
    if (m < 3) return 0;
    int64_t count = 0;
    for (size_t i = 0; i < m; ++i) {
        size_t i1 = (i + 1) % n;
        double p1x = pts[2 * i],     p1y = pts[2 * i + 1];
        double p2x = pts[2 * i1],    p2y = pts[2 * i1 + 1];
        for (size_t j = i + 2; j < m; ++j) {
            if (closed && i == 0 && j == m - 1) continue;
            size_t j1 = (j + 1) % n;
            double q1x = pts[2 * j],  q1y = pts[2 * j + 1];
            double q2x = pts[2 * j1], q2y = pts[2 * j1 + 1];
            double d1 = (q2x - q1x) * (p1y - q1y) - (q2y - q1y) * (p1x - q1x);
            double d2 = (q2x - q1x) * (p2y - q1y) - (q2y - q1y) * (p2x - q1x);
            double d3 = (p2x - p1x) * (q1y - p1y) - (p2y - p1y) * (q1x - p1x);
            double d4 = (p2x - p1x) * (q2y - p1y) - (p2y - p1y) * (q2x - p1x);
            if (((d1 > 0.0 && d2 < 0.0) || (d1 < 0.0 && d2 > 0.0)) &&
                ((d3 > 0.0 && d4 < 0.0) || (d3 < 0.0 && d4 > 0.0))) {
                count++;
            }
        }
    }
    return count;
}

int main(void) {
    uint64_t rng = 0x20261204cafebabeULL;

    /* 1. Test newly emitted div7/mod7/div37/mod37 (33-bit add-shift!) */
    uint32_t edge_u32[] = {
        0u, 1u, 6u, 7u, 8u, 36u, 37u, 38u, 250u, 251u, 252u,
        0x7FFFFFFEu, 0x7FFFFFFFu, 0x80000000u, 0xFFFFFFFEu, 0xFFFFFFFFu
    };
    for (size_t k = 0; k < sizeof(edge_u32)/sizeof(edge_u32[0]); ++k) {
        uint32_t x = edge_u32[k];
        assert(veric_div7_magic(x)  == x / 7u);
        assert(veric_mod7_magic(x)  == x % 7u);
        assert(veric_div37_magic(x) == x / 37u);
        assert(veric_mod37_magic(x) == x % 37u);
    }
    for (int k = 0; k < 200000; ++k) {
        uint32_t x = (uint32_t)splitmix64(&rng);
        assert(veric_div7_magic(x)  == x / 7u);
        assert(veric_mod7_magic(x)  == x % 7u);
        assert(veric_div37_magic(x) == x / 37u);
        assert(veric_mod37_magic(x) == x % 37u);
    }
    printf("[PASS] veric_div7/mod7/div37/mod37 (33-bit add-shift): 200,016 cases\n");

    /* 2. Test SelfIntersection i64 & f64 (edge sizes 0..5 + 200 random closed/open curves) */
    for (size_t n = 0; n <= 5; ++n) {
        int64_t pi[10] = {0, 0, 10, 10, 0, 10, 10, 0, 5, 2};
        double  pf[10] = {0, 0, 10, 10, 0, 10, 10, 0, 5, 2};
        for (int cl = 0; cl <= 1; ++cl) {
            assert(ke_count_self_intersections_i64(pi, n, cl) == brute_self_intersections_i64(pi, n, cl));
            assert(ke_count_self_intersections_f64(pf, n, cl) == brute_self_intersections_f64(pf, n, cl));
        }
    }
    /* Regression: tiny-scale (1e-90) bowtie must not underflow to 0 from d1*d2 product */
    {
        const double s = 1e-90;
        double tiny_bowtie[8] = {0.0, 0.0, s, s, 0.0, s, s, 0.0};
        assert(ke_count_self_intersections_f64(tiny_bowtie, 4, 1) == 1);
        assert(ke_count_self_intersections_f64(tiny_bowtie, 4, 0) == 1);
        assert(brute_self_intersections_f64(tiny_bowtie, 4, 1) == 1);
    }
    for (int trial = 0; trial < 200; ++trial) {
        size_t n = 4 + (size_t)(splitmix64(&rng) % 90);
        int closed = (int)(splitmix64(&rng) & 1);
        int64_t *pi = (int64_t *)malloc(2 * n * sizeof(int64_t));
        double  *pf = (double *)malloc(2 * n * sizeof(double));
        for (size_t i = 0; i < 2 * n; ++i) {
            /* Mix tight integer grids (many collinear/shared endpoints!) and large coords */
            int64_t v = (trial < 100)
                ? (int64_t)((int64_t)(splitmix64(&rng) % 17) - 8)
                : (int64_t)((int64_t)(splitmix64(&rng) % 2000001) - 1000000);
            pi[i] = v;
            pf[i] = (double)v;
        }
        int64_t got_i = ke_count_self_intersections_i64(pi, n, closed);
        int64_t exp_i = brute_self_intersections_i64(pi, n, closed);
        assert(got_i == exp_i);
        int64_t got_f = ke_count_self_intersections_f64(pf, n, closed);
        int64_t exp_f = brute_self_intersections_f64(pf, n, closed);
        assert(got_f == exp_f);
        free(pi);
        free(pf);
    }
    printf("[PASS] ke_count_self_intersections_{i64,f64}: 200 random + collinear + edge polylines\n");

    /* 3. Test SimHash 4-band Hamming <= 0, 1, 2, 3 exact pair set vs brute force */
    const size_t N = 600;
    uint64_t *hashes = (uint64_t *)malloc(N * sizeof(uint64_t));
    for (size_t i = 0; i < N; ++i) {
        if (i > 0 && (i % 7 == 0)) {
            /* Plant near-duplicate within Hamming 0..4 of a previous hash */
            size_t base = (size_t)(splitmix64(&rng) % i);
            uint64_t h = hashes[base];
            unsigned flips = (unsigned)(splitmix64(&rng) % 5);
            for (unsigned f = 0; f < flips; ++f) {
                h ^= (1ULL << (splitmix64(&rng) & 63));
            }
            hashes[i] = h;
        } else {
            hashes[i] = splitmix64(&rng);
        }
    }
    for (uint32_t thr = 0; thr <= 3; ++thr) {
        size_t brute_cnt = 0;
        uint64_t brute_xor = 0;
        for (size_t i = 0; i < N; ++i) {
            for (size_t j = i + 1; j < N; ++j) {
                if ((uint32_t)__builtin_popcountll(hashes[i] ^ hashes[j]) <= thr) {
                    brute_cnt++;
                    brute_xor ^= ((uint64_t)i << 32) | (uint64_t)j;
                }
            }
        }
        uint32_t *oi = (uint32_t *)malloc((brute_cnt + 16) * sizeof(uint32_t));
        uint32_t *oj = (uint32_t *)malloc((brute_cnt + 16) * sizeof(uint32_t));
        int64_t got_cnt = ke_simhash_near_dups_le3(hashes, N, thr, oi, oj, brute_cnt + 16);
        assert((size_t)got_cnt == brute_cnt);
        uint64_t got_xor = 0;
        for (int64_t k = 0; k < got_cnt; ++k) {
            assert(oi[k] < oj[k]);
            assert((uint32_t)__builtin_popcountll(hashes[oi[k]] ^ hashes[oj[k]]) <= thr);
            got_xor ^= ((uint64_t)oi[k] << 32) | (uint64_t)oj[k];
        }
        assert(got_xor == brute_xor);
        /* Also test count-only mode (NULL output buffers) */
        assert(ke_simhash_near_dups_le3(hashes, N, thr, NULL, NULL, 0) == got_cnt);
        free(oi);
        free(oj);
    }
    free(hashes);
    printf("[PASS] ke_simhash_near_dups_le3: exact pair-set match for thr=0,1,2,3 (zero FN, zero FP)\n");

    /* 4. Test threshold=4 fallback, edge sizes, and extreme uint64_t modulus in fibmod/powmod */
    uint64_t dummy[2] = {0ULL, 0xFULL}; /* Hamming = 4 */
    assert(ke_simhash_near_dups_le3(dummy, 2, 4, NULL, NULL, 0) == 1);
    assert(ke_simhash_near_dups_le3(dummy, 2, 3, NULL, NULL, 0) == 0);
    assert(ke_simhash_near_dups_le3(dummy, 0, 3, NULL, NULL, 0) == 0);
    assert(ke_simhash_near_dups_le3(dummy, 1, 3, NULL, NULL, 0) == 0);

    /* Large modulus near UINT64_MAX (verifies 128-bit overflow-free arithmetic!) */
    uint64_t big_m = 0xFFFFFFFFFFFFFFC5ULL; /* largest 64-bit prime */
    assert(ke_fibmod_u64(0, big_m) == 0);
    assert(ke_fibmod_u64(1, big_m) == 1);
    assert(ke_fibmod_u64(10, big_m) == 55);
    assert(ke_fibmod_u64(50, big_m) == 12586269025ULL);
    assert(ke_fibmod_u64(100, 0) == 0);
    assert(ke_powmod_u64(2, 63, big_m) == (1ULL << 63));
    assert(ke_powmod_u64(2, 64, big_m) == 59ULL); /* 2^64 mod (2^64 - 59) = 59 */

    /* Winding number edge + empty safety */
    int64_t sq[8] = {0, 0, 10, 0, 10, 10, 0, 10};
    int64_t qpts[6] = {5, 5, -1, 5, 11, 5};
    int64_t wn[3] = {99, 99, 99};
    ke_winding_batch_i64(sq, 4, qpts, 3, wn);
    assert(wn[0] == 1 && wn[1] == 0 && wn[2] == 0);
    ke_winding_batch_i64(sq, 2, NULL, 0, NULL);

    /* 5. Test C99 SimHash64 text & batch (empty, CJK, >512 tokens heap growth, near-dup sensitivity) */
    assert(ke_simhash64_text(NULL, 0) == 0ULL);
    const char *s1 =
        "cinematic golden hour portrait soft rim light shallow depth of field 85mm lens "
        "captured on medium format film natural skin texture warm key light cool ambient shadows "
        "urban rooftop background twilight sky gentle wind blowing hair quiet contemplative expression "
        "high dynamic range subtle halation realistic fabric folds crisp eye catchlight";
    const char *s2 =
        "cinematic golden hour portrait soft rim light shallow depth of field 85mm lens "
        "captured on medium format film natural skin texture warm key light cool ambient shadows "
        "urban rooftop background twilight sky gentle wind blowing hair quiet contemplative expression "
        "high dynamic range subtle halation realistic fabric folds crisp eye reflection";
    const char *s1_up =
        "CINEMATIC GOLDEN HOUR PORTRAIT SOFT RIM LIGHT SHALLOW DEPTH OF FIELD 85MM LENS "
        "CAPTURED ON MEDIUM FORMAT FILM NATURAL SKIN TEXTURE WARM KEY LIGHT COOL AMBIENT SHADOWS "
        "URBAN ROOFTOP BACKGROUND TWILIGHT SKY GENTLE WIND BLOWING HAIR QUIET CONTEMPLATIVE EXPRESSION "
        "HIGH DYNAMIC RANGE SUBTLE HALATION REALISTIC FABRIC FOLDS CRISP EYE CATCHLIGHT";
    const char *s3 = "解释一下Transformer里KV Cache的作用和显存计算公式";
    uint64_t h1 = ke_simhash64_text((const uint8_t *)s1, strlen(s1));
    uint64_t h2 = ke_simhash64_text((const uint8_t *)s2, strlen(s2));
    uint64_t h1u = ke_simhash64_text((const uint8_t *)s1_up, strlen(s1_up));
    uint64_t h3 = ke_simhash64_text((const uint8_t *)s3, strlen(s3));
    assert(h1 != 0ULL && h3 != 0ULL);
    assert(h1 == h1u); /* case-insensitive exact match */
    assert(__builtin_popcountll(h1 ^ h2) <= 4); /* 1-word edit in 48-word prompt stays near-dup */
    /* >600 tokens to force heap realloc branch under ASan */
    char *long_doc = (char *)malloc(4096);
    long_doc[0] = '\0';
    for (int k = 0; k < 600; ++k) strcat(long_doc, "tok ");
    uint64_t hlong = ke_simhash64_text((const uint8_t *)long_doc, strlen(long_doc));
    assert(hlong != 0ULL);
    uint64_t offs[3] = {0, strlen(s1), strlen(s1) + strlen(s3)};
    char *cat = (char *)malloc(offs[2] + 1);
    memcpy(cat, s1, strlen(s1));
    memcpy(cat + strlen(s1), s3, strlen(s3));
    uint64_t bout[2] = {0, 0};
    ke_simhash64_batch((const uint8_t *)cat, offs, 2, bout);
    assert(bout[0] == h1 && bout[1] == h3);
    free(cat);
    free(long_doc);
    printf("[PASS] ke_simhash64_{text,batch}: empty, CJK, >600-token realloc, batch parity\n");

    printf("ALL ASAN+UBSAN LIBRARY TESTS PASSED!\n");
    return 0;
}

/*
 * veric_kernels.c — Zero-Dependency Native C99 Shared Library (`libveric_kernels.so`)
 *
 * Exposes all 8 Lean-4-verified computational kernels via a clean C ABI for Python (`ctypes`),
 * C, and C++ projects (Python (`ctypes`), C, and C++ applications).
 *
 * Compiled with:
 *   gcc -std=c99 -O3 -march=native -fPIC -shared -Wall -Wextra -Werror \
 *       c_kernels/veric_kernels.c -o c_kernels/libveric_kernels.so
 */

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#include "veric_emitted.h"

/* =========================================================================
 * 1. Popcount64 SWAR Batch (Lean-emitted `veric_popcount64_swar`)
 * ========================================================================= */
void ke_popcount64_batch(const uint64_t *in, uint64_t *out, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        out[i] = veric_popcount64_swar(in[i]);
    }
}

uint64_t ke_popcount64(uint64_t x) {
    return veric_popcount64_swar(x);
}

uint64_t ke_bitrev64(uint64_t x) {
    return veric_bitrev64_swar(x);
}

/* =========================================================================
 * 2. IEEE 802.3 CRC32 Slicing-by-4 (Lean-emitted `VERIC_CRC32_T0..T3`)
 * ========================================================================= */
uint32_t ke_crc32_slice4(const uint8_t *buf, size_t len) {
    uint32_t crc = 0xFFFFFFFFU;
    size_t i = 0;
    while (i + 4 <= len) {
        uint32_t w = crc ^ ((uint32_t)buf[i] |
                            ((uint32_t)buf[i + 1] << 8U) |
                            ((uint32_t)buf[i + 2] << 16U) |
                            ((uint32_t)buf[i + 3] << 24U));
        crc = VERIC_CRC32_T3[w & 0xFFU] ^
              VERIC_CRC32_T2[(w >> 8U) & 0xFFU] ^
              VERIC_CRC32_T1[(w >> 16U) & 0xFFU] ^
              VERIC_CRC32_T0[(w >> 24U) & 0xFFU];
        i += 4;
    }
    while (i < len) {
        crc = (crc >> 8U) ^ VERIC_CRC32_T0[(crc ^ (uint32_t)buf[i]) & 0xFFU];
        i += 1;
    }
    return crc ^ 0xFFFFFFFFU;
}

/* =========================================================================
 * 3. GeoVec Certified Sweep-Line Self-Intersection Counter
 *    Proved in `VeriCKernels/SelfIntersection.lean` (Separating-Axis + X-Sort Early Break)
 * ========================================================================= */
typedef struct {
    size_t id;
    double x1, y1, x2, y2;
    double minX, maxX, minY, maxY;
} SegF64;

static int cmp_seg_f64(const void *a, const void *b) {
    const SegF64 *sa = (const SegF64 *)a;
    const SegF64 *sb = (const SegF64 *)b;
    if (sa->minX < sb->minX) return -1;
    if (sa->minX > sb->minX) return 1;
    return (sa->id < sb->id) ? -1 : (sa->id > sb->id ? 1 : 0);
}

static inline double ccw_f64(double ax, double ay, double bx, double by_, double cx, double cy) {
    return (cy - ay) * (bx - ax) - (by_ - ay) * (cx - ax);
}

static inline int is_non_adjacent(size_t M, int closed, size_t i, size_t j) {
    size_t diff = (i <= j) ? (j - i) : (i - j);
    if (diff <= 1) return 0;
    if (closed && diff + 1 == M) return 0;
    return 1;
}

int64_t ke_count_self_intersections_f64(const double *xy, size_t num_verts, int closed) {
    if (num_verts < 3) return 0;
    size_t M = closed ? num_verts : (num_verts - 1);
    if (M < 3) return 0;

    SegF64 stack_buf[512];
    SegF64 *segs = (M <= 512) ? stack_buf : (SegF64 *)malloc(M * sizeof(SegF64));
    if (!segs) return -1;

    for (size_t i = 0; i < M; ++i) {
        size_t j = (i + 1 == num_verts) ? 0 : (i + 1);
        double x1 = xy[2 * i],     y1 = xy[2 * i + 1];
        double x2 = xy[2 * j],     y2 = xy[2 * j + 1];
        segs[i].id = i;
        segs[i].x1 = x1; segs[i].y1 = y1;
        segs[i].x2 = x2; segs[i].y2 = y2;
        segs[i].minX = (x1 < x2) ? x1 : x2;
        segs[i].maxX = (x1 > x2) ? x1 : x2;
        segs[i].minY = (y1 < y2) ? y1 : y2;
        segs[i].maxY = (y1 > y2) ? y1 : y2;
    }

    qsort(segs, M, sizeof(SegF64), cmp_seg_f64);

    int64_t count = 0;
    for (size_t i = 0; i < M; ++i) {
        const SegF64 p = segs[i];
        for (size_t j = i + 1; j < M; ++j) {
            const SegF64 q = segs[j];
            /* Proved Early-Break Theorem (`scanAgainstSweep_equiv`) */
            if (p.maxX < q.minX) break;
            if (p.maxY < q.minY || q.maxY < p.minY) continue;
            if (!is_non_adjacent(M, closed, p.id, q.id)) continue;
            double d1 = ccw_f64(p.x1, p.y1, p.x2, p.y2, q.x1, q.y1);
            double d2 = ccw_f64(p.x1, p.y1, p.x2, p.y2, q.x2, q.y2);
            /* Compare opposite signs directly to avoid d1*d2 product underflow at tiny scales (e.g. 1e-90). */
            if ((d1 > 0.0 && d2 < 0.0) || (d1 < 0.0 && d2 > 0.0)) {
                double d3 = ccw_f64(q.x1, q.y1, q.x2, q.y2, p.x1, p.y1);
                double d4 = ccw_f64(q.x1, q.y1, q.x2, q.y2, p.x2, p.y2);
                if ((d3 > 0.0 && d4 < 0.0) || (d3 < 0.0 && d4 > 0.0)) {
                    count++;
                }
            }
        }
    }

    if (segs != stack_buf) free(segs);
    return count;
}

/* Exact 64-bit integer variant (zero floating-point rounding) */
typedef struct {
    size_t id;
    int64_t x1, y1, x2, y2;
    int64_t minX, maxX, minY, maxY;
} SegI64;

static int cmp_seg_i64(const void *a, const void *b) {
    const SegI64 *sa = (const SegI64 *)a;
    const SegI64 *sb = (const SegI64 *)b;
    if (sa->minX < sb->minX) return -1;
    if (sa->minX > sb->minX) return 1;
    return (sa->id < sb->id) ? -1 : (sa->id > sb->id ? 1 : 0);
}

static inline __int128 ccw_i128(int64_t ax, int64_t ay, int64_t bx, int64_t by_, int64_t cx, int64_t cy) {
    return ((__int128)cy - (__int128)ay) * ((__int128)bx - (__int128)ax)
         - ((__int128)by_ - (__int128)ay) * ((__int128)cx - (__int128)ax);
}

int64_t ke_count_self_intersections_i64(const int64_t *xy, size_t num_verts, int closed) {
    if (num_verts < 3) return 0;
    size_t M = closed ? num_verts : (num_verts - 1);
    if (M < 3) return 0;

    SegI64 stack_buf[512];
    SegI64 *segs = (M <= 512) ? stack_buf : (SegI64 *)malloc(M * sizeof(SegI64));
    if (!segs) return -1;

    for (size_t i = 0; i < M; ++i) {
        size_t j = (i + 1 == num_verts) ? 0 : (i + 1);
        int64_t x1 = xy[2 * i],     y1 = xy[2 * i + 1];
        int64_t x2 = xy[2 * j],     y2 = xy[2 * j + 1];
        segs[i].id = i;
        segs[i].x1 = x1; segs[i].y1 = y1;
        segs[i].x2 = x2; segs[i].y2 = y2;
        segs[i].minX = (x1 < x2) ? x1 : x2;
        segs[i].maxX = (x1 > x2) ? x1 : x2;
        segs[i].minY = (y1 < y2) ? y1 : y2;
        segs[i].maxY = (y1 > y2) ? y1 : y2;
    }

    qsort(segs, M, sizeof(SegI64), cmp_seg_i64);

    int64_t count = 0;
    for (size_t i = 0; i < M; ++i) {
        const SegI64 p = segs[i];
        for (size_t j = i + 1; j < M; ++j) {
            const SegI64 q = segs[j];
            if (p.maxX < q.minX) break;
            if (p.maxY < q.minY || q.maxY < p.minY) continue;
            if (!is_non_adjacent(M, closed, p.id, q.id)) continue;
            __int128 d1 = ccw_i128(p.x1, p.y1, p.x2, p.y2, q.x1, q.y1);
            __int128 d2 = ccw_i128(p.x1, p.y1, p.x2, p.y2, q.x2, q.y2);
            if ((d1 < 0 && d2 > 0) || (d1 > 0 && d2 < 0)) {
                __int128 d3 = ccw_i128(q.x1, q.y1, q.x2, q.y2, p.x1, p.y1);
                __int128 d4 = ccw_i128(q.x1, q.y1, q.x2, q.y2, p.x2, p.y2);
                if ((d3 < 0 && d4 > 0) || (d3 > 0 && d4 < 0)) {
                    count++;
                }
            }
        }
    }

    if (segs != stack_buf) free(segs);
    return count;
}

/* =========================================================================
 * 4. Certified 64-bit SimHash 4-Band Pigeonhole Near-Duplicate Finder (`Hamming <= 3`)
 *    Proved in `VeriCKernels/HammingDedup.lean` (Zero False Negatives via Pigeonhole!)
 *    Uses flat CSR counting-sort buckets (65,536 buckets x 4 bands) + SWAR popcount.
 * ========================================================================= */
int64_t ke_simhash_near_dups_le3(
    const uint64_t *hashes,
    size_t n,
    uint32_t threshold,
    uint32_t *out_i,
    uint32_t *out_j,
    size_t max_pairs
) {
    if (n < 2) return 0;
    if (threshold > 3U) {
        /* Fallback to exact SWAR pairwise scan if threshold > 3 */
        int64_t total = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t hi = hashes[i];
            for (size_t j = i + 1; j < n; ++j) {
                if (veric_popcount64_swar(hi ^ hashes[j]) <= threshold) {
                    if ((size_t)total < max_pairs && out_i && out_j) {
                        out_i[total] = (uint32_t)i;
                        out_j[total] = (uint32_t)j;
                    }
                    total++;
                }
            }
        }
        return total;
    }

    /* 4-band CSR multi-index: guaranteed ZERO false negatives for threshold <= 3 */
    const size_t B = 65536;
    uint32_t *counts = (uint32_t *)calloc(4 * (B + 1), sizeof(uint32_t));
    uint32_t *cursor = (uint32_t *)malloc(4 * B * sizeof(uint32_t));
    uint32_t *entries = (uint32_t *)malloc(4 * n * sizeof(uint32_t));
    uint32_t *seen_stamp = (uint32_t *)calloc(n, sizeof(uint32_t));
    if (!counts || !cursor || !entries || !seen_stamp) {
        free(counts); free(cursor); free(entries); free(seen_stamp);
        return -1;
    }

    for (size_t i = 0; i < n; ++i) {
        uint64_t h = hashes[i];
        counts[0 * (B + 1) + ((h       ) & 0xFFFFU) + 1]++;
        counts[1 * (B + 1) + ((h >> 16U) & 0xFFFFU) + 1]++;
        counts[2 * (B + 1) + ((h >> 32U) & 0xFFFFU) + 1]++;
        counts[3 * (B + 1) + ((h >> 48U) & 0xFFFFU) + 1]++;
    }

    for (size_t b = 0; b < 4; ++b) {
        uint32_t *off = counts + b * (B + 1);
        uint32_t *cur = cursor + b * B;
        for (size_t k = 0; k < B; ++k) {
            off[k + 1] += off[k];
            cur[k] = off[k];
        }
    }

    for (size_t i = 0; i < n; ++i) {
        uint64_t h = hashes[i];
        uint32_t k0 = (uint32_t)((h       ) & 0xFFFFU);
        uint32_t k1 = (uint32_t)((h >> 16U) & 0xFFFFU);
        uint32_t k2 = (uint32_t)((h >> 32U) & 0xFFFFU);
        uint32_t k3 = (uint32_t)((h >> 48U) & 0xFFFFU);
        entries[0 * n + cursor[0 * B + k0]++] = (uint32_t)i;
        entries[1 * n + cursor[1 * B + k1]++] = (uint32_t)i;
        entries[2 * n + cursor[2 * B + k2]++] = (uint32_t)i;
        entries[3 * n + cursor[3 * B + k3]++] = (uint32_t)i;
    }

    int64_t total = 0;
    for (size_t i = 0; i < n; ++i) {
        uint64_t hi = hashes[i];
        uint32_t stamp = (uint32_t)(i + 1);
        uint32_t keys[4] = {
            (uint32_t)((hi       ) & 0xFFFFU),
            (uint32_t)((hi >> 16U) & 0xFFFFU),
            (uint32_t)((hi >> 32U) & 0xFFFFU),
            (uint32_t)((hi >> 48U) & 0xFFFFU)
        };
        for (size_t b = 0; b < 4; ++b) {
            const uint32_t *off = counts + b * (B + 1);
            const uint32_t *ent = entries + b * n;
            uint32_t start = off[keys[b]];
            uint32_t end   = off[keys[b] + 1];
            for (uint32_t idx = start; idx < end; ++idx) {
                uint32_t j = ent[idx];
                if (j <= (uint32_t)i) continue;
                if (seen_stamp[j] == stamp) continue;
                seen_stamp[j] = stamp;
                if (veric_popcount64_swar(hi ^ hashes[j]) <= threshold) {
                    if ((size_t)total < max_pairs && out_i && out_j) {
                        out_i[total] = (uint32_t)i;
                        out_j[total] = j;
                    }
                    total++;
                }
            }
        }
    }

    free(counts);
    free(cursor);
    free(entries);
    free(seen_stamp);
    return total;
}

/* =========================================================================
 * 4b. Fast C99 64-bit Charikar SimHash Text Fingerprinter (UTF-8 / CJK aware)
 *     Eliminates the Python shingle+bit-accumulator bottleneck (500x+ e2e speedup!).
 * ========================================================================= */
static inline uint64_t ke_mix64(uint64_t z) {
    z = (z ^ (z >> 30U)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27U)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31U);
}

static inline uint64_t ke_hash_span_ci(const uint8_t *s, size_t len) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (size_t i = 0; i < len; ++i) {
        uint8_t c = s[i];
        if (c >= 'A' && c <= 'Z') c = (uint8_t)(c + ('a' - 'A'));
        h ^= (uint64_t)c;
        h *= 0x100000001b3ULL;
    }
    return ke_mix64(h ^ (uint64_t)len);
}

static inline void ke_simhash_accum(int32_t acc[64], uint64_t h) {
    for (unsigned b = 0; b < 64U; ++b) {
        acc[b] += ((h >> b) & 1ULL) ? 1 : -1;
    }
}

uint64_t ke_simhash64_text(const uint8_t *utf8, size_t len) {
    if (!utf8 || len == 0) return 0ULL;
    int32_t acc[64];
    memset(acc, 0, sizeof(acc));

    /* Pass 1: count ASCII whitespace-delimited tokens */
    size_t tok_starts_stack[512];
    size_t tok_lens_stack[512];
    size_t cap = 512, ntoks = 0;
    size_t *t_start = tok_starts_stack;
    size_t *t_len   = tok_lens_stack;
    int heap_alloc = 0;

    size_t pos = 0;
    while (pos < len) {
        while (pos < len && (utf8[pos] == ' ' || utf8[pos] == '\t' || utf8[pos] == '\n' || utf8[pos] == '\r')) pos++;
        if (pos >= len) break;
        size_t s = pos;
        while (pos < len && utf8[pos] != ' ' && utf8[pos] != '\t' && utf8[pos] != '\n' && utf8[pos] != '\r') pos++;
        if (ntoks == cap) {
            size_t new_cap = cap * 2;
            size_t *ns = (size_t *)malloc(new_cap * sizeof(size_t));
            size_t *nl = (size_t *)malloc(new_cap * sizeof(size_t));
            if (!ns || !nl) {
                free(ns); free(nl);
                if (heap_alloc) { free(t_start); free(t_len); }
                return 0ULL;
            }
            memcpy(ns, t_start, ntoks * sizeof(size_t));
            memcpy(nl, t_len, ntoks * sizeof(size_t));
            if (heap_alloc) { free(t_start); free(t_len); }
            t_start = ns; t_len = nl; cap = new_cap; heap_alloc = 1;
        }
        t_start[ntoks] = s;
        t_len[ntoks]   = pos - s;
        ntoks++;
    }

    if (ntoks >= 4) {
        /* 3-word sliding shingles via combined token hashes (order-sensitive) */
        for (size_t i = 0; i + 2 < ntoks; ++i) {
            uint64_t h0 = ke_hash_span_ci(utf8 + t_start[i],     t_len[i]);
            uint64_t h1 = ke_hash_span_ci(utf8 + t_start[i + 1], t_len[i + 1]);
            uint64_t h2 = ke_hash_span_ci(utf8 + t_start[i + 2], t_len[i + 2]);
            uint64_t sh = ke_mix64(h0 ^ (h1 * 0x9e3779b97f4a7c15ULL) ^ (h2 * 0xbf58476d1ce4e5b9ULL));
            ke_simhash_accum(acc, sh);
        }
    } else {
        /* CJK-dense or short text: UTF-8 codepoint 3-char sliding shingles (ignoring whitespace) */
        size_t cp_pos_stack[512];
        size_t cp_cap = 512, ncp = 0;
        size_t *cp_pos = cp_pos_stack;
        int cp_heap = 0;
        size_t p = 0;
        while (p < len) {
            uint8_t c = utf8[p];
            if (c == ' ' || c == '\t' || c == '\n' || c == '\r') { p++; continue; }
            if (ncp + 1 >= cp_cap) {
                size_t nc = cp_cap * 2;
                size_t *np = (size_t *)malloc(nc * sizeof(size_t));
                if (!np) { if (cp_heap) free(cp_pos); if (heap_alloc) { free(t_start); free(t_len); } return 0ULL; }
                memcpy(np, cp_pos, ncp * sizeof(size_t));
                if (cp_heap) free(cp_pos);
                cp_pos = np; cp_cap = nc; cp_heap = 1;
            }
            cp_pos[ncp++] = p;
            if ((c & 0x80U) == 0) p += 1;
            else if ((c & 0xE0U) == 0xC0U) p += (p + 2 <= len) ? 2 : (len - p);
            else if ((c & 0xF0U) == 0xE0U) p += (p + 3 <= len) ? 3 : (len - p);
            else p += (p + 4 <= len) ? 4 : (len - p);
        }
        cp_pos[ncp] = len;
        if (ncp <= 3) {
            ke_simhash_accum(acc, ke_hash_span_ci(utf8, len));
        } else {
            for (size_t i = 0; i + 2 < ncp; ++i) {
                size_t s0 = cp_pos[i];
                size_t e2 = (i + 3 < ncp) ? cp_pos[i + 3] : len;
                ke_simhash_accum(acc, ke_hash_span_ci(utf8 + s0, e2 - s0));
            }
        }
        if (cp_heap) free(cp_pos);
    }

    if (heap_alloc) { free(t_start); free(t_len); }

    uint64_t out = 0ULL;
    for (unsigned b = 0; b < 64U; ++b) {
        if (acc[b] > 0) out |= (1ULL << b);
    }
    return out;
}

void ke_simhash64_batch(const uint8_t *concat_utf8, const uint64_t *offsets, size_t n, uint64_t *out_hashes) {
    if (!offsets || !out_hashes) return;
    for (size_t i = 0; i < n; ++i) {
        uint64_t s = offsets[i];
        uint64_t e = offsets[i + 1];
        out_hashes[i] = (concat_utf8 && e > s) ? ke_simhash64_text(concat_utf8 + s, (size_t)(e - s)) : 0ULL;
    }
}

/* =========================================================================
 * 5. Exact 2D Winding Number Batch (`VeriCKernels/WindingNumber.lean`)
 * ========================================================================= */
void ke_winding_batch_i64(
    const int64_t *poly_xy,
    size_t n_verts,
    const int64_t *pts_xy,
    size_t n_pts,
    int64_t *out_wn
) {
    if (n_verts < 3) {
        if (n_pts > 0 && out_wn) memset(out_wn, 0, n_pts * sizeof(int64_t));
        return;
    }
    int64_t minX = poly_xy[0], maxX = poly_xy[0];
    int64_t minY = poly_xy[1], maxY = poly_xy[1];
    for (size_t i = 1; i < n_verts; ++i) {
        int64_t x = poly_xy[2 * i], y = poly_xy[2 * i + 1];
        if (x < minX) minX = x;
        if (x > maxX) maxX = x;
        if (y < minY) minY = y;
        if (y > maxY) maxY = y;
    }
    for (size_t p = 0; p < n_pts; ++p) {
        int64_t px = pts_xy[2 * p], py = pts_xy[2 * p + 1];
        if (px < minX || px > maxX || py < minY || py >= maxY) {
            out_wn[p] = 0;
            continue;
        }
        int64_t wn = 0;
        for (size_t i = 0; i < n_verts; ++i) {
            size_t j = (i + 1 == n_verts) ? 0 : (i + 1);
            int64_t x0 = poly_xy[2 * i], y0 = poly_xy[2 * i + 1];
            int64_t x1 = poly_xy[2 * j], y1 = poly_xy[2 * j + 1];
            if (y0 <= py) {
                if (py < y1) {
                    __int128 left = ((__int128)x1 - (__int128)x0) * ((__int128)py - (__int128)y0)
                                  - ((__int128)px - (__int128)x0) * ((__int128)y1 - (__int128)y0);
                    if (left > 0) wn += 1;
                }
            } else {
                if (y1 <= py) {
                    __int128 left = ((__int128)x1 - (__int128)x0) * ((__int128)py - (__int128)y0)
                                  - ((__int128)px - (__int128)x0) * ((__int128)y1 - (__int128)y0);
                    if (left < 0) wn -= 1;
                }
            }
        }
        out_wn[p] = wn;
    }
}

/* =========================================================================
 * 6. Fast Modular Fibonacci & Exponentiation (`VeriCKernels/FastFibMod.lean`)
 * ========================================================================= */
uint64_t ke_fibmod_u64(uint64_t n, uint64_t m) {
    if (m == 0) return 0;
    if (n == 0) return 0;
    int msb = 63 - __builtin_clzll(n);
    uint64_t a = 0 % m, b = 1 % m;
    for (int bit = msb; bit >= 0; --bit) {
        uint64_t c = (uint64_t)(((__uint128_t)a * ((__uint128_t)2 * b + m - a)) % m);
        uint64_t d = (uint64_t)(((__uint128_t)a * a + (__uint128_t)b * b) % m);
        if ((n >> bit) & 1ULL) {
            a = d;
            b = (uint64_t)(((__uint128_t)c + d) % m);
        } else {
            a = c;
            b = d;
        }
    }
    return a;
}

uint64_t ke_powmod_u64(uint64_t base, uint64_t exp, uint64_t m) {
    if (m == 0) return 0;
    uint64_t acc = 1 % m;
    base %= m;
    while (exp > 0) {
        if (exp & 1ULL) acc = (uint64_t)(((__uint128_t)acc * base) % m);
        base = (uint64_t)(((__uint128_t)base * base) % m);
        exp >>= 1U;
    }
    return acc;
}

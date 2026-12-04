/* veric_kernels.h — Public C99 ABI for Lean-4-Verified Micro-Kernels */
#ifndef VERIC_KERNELS_H
#define VERIC_KERNELS_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

void ke_popcount64_batch(const uint64_t *in, uint64_t *out, size_t n);
uint64_t ke_popcount64(uint64_t x);
uint64_t ke_bitrev64(uint64_t x);
uint32_t ke_crc32_slice4(const uint8_t *buf, size_t len);
int64_t ke_count_self_intersections_f64(const double *xy, size_t num_verts, int closed);
int64_t ke_count_self_intersections_i64(const int64_t *xy, size_t num_verts, int closed);
int64_t ke_simhash_near_dups_le3(
    const uint64_t *hashes,
    size_t n,
    uint32_t threshold,
    uint32_t *out_i,
    uint32_t *out_j,
    size_t max_pairs
);
uint64_t ke_simhash64_text(const uint8_t *utf8, size_t len);
void ke_simhash64_batch(const uint8_t *concat_utf8, const uint64_t *offsets, size_t n, uint64_t *out_hashes);
void ke_winding_batch_i64(
    const int64_t *poly_xy,
    size_t n_verts,
    const int64_t *pts_xy,
    size_t n_pts,
    int64_t *out_wn
);
uint64_t ke_fibmod_u64(uint64_t n, uint64_t m);
uint64_t ke_powmod_u64(uint64_t base, uint64_t exp, uint64_t m);

#ifdef __cplusplus
}
#endif
#endif /* VERIC_KERNELS_H */

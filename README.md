# verified-c99-kernels

[![Lean 4.36.0 + C99 ASan/UBSan CI](https://github.com/h1neolzr7f/verified-c99-kernels/actions/workflows/verify.yml/badge.svg)](https://github.com/h1neolzr7f/verified-c99-kernels/actions/workflows/verify.yml)
[![Lean 4.36.0 Pure Core](https://img.shields.io/badge/Lean-4.36.0%20(Zero%20Mathlib)-blue.svg)](lean/lean-toolchain)
[![C99 Zero Deps](https://img.shields.io/badge/C99-Zero%20Deps%20%7C%20ASan%2BUBSan-brightgreen.svg)](c_src/veric_kernels.c)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Standalone, zero-dependency **C99 micro-kernel library** whose bit-level and geometric core routines are **universally proved equivalent to mathematical specifications in pure-core Lean 4.36.0** (zero Mathlib, zero `sorry`, zero `native_decide`, 34 theorems strictly within `{propext, Classical.choice, Quot.sound}`), **mechanically emitted from verified Lean ASTs** into [`c_src/veric_emitted.h`](c_src/veric_emitted.h) (checked byte-for-byte in CI), and hardened under **GCC `-Wall -Wextra -Werror` + AddressSanitizer + UndefinedBehaviorSanitizer**.

## Why This Exists

Low-level C99 optimizations (SWAR bit-twiddling, magic-multiplier division, CRC32 slicing-by-4 tables, sweep-line geometric pruning, 4-band SimHash pigeonhole indexing) are notoriously prone to subtle edge-case bugs (e.g., 33-bit carry overflow in unsigned magic division, collinear/boundary winding edge cases, or false negatives in LSH band pruning). This repository closes the gap end-to-end:

1. **Universal Lean 4.36.0 Proofs (3,624 LOC, Zero Mathlib)**: Every optimized kernel and pruning invariant is proved equivalent to its textbook reference specification over the full `UInt32` / `UInt64` / `Int` / `List` domain in [`lean/VeriCKernels/`](lean/VeriCKernels/).
2. **Zero-Transcription-Gap C99 Code Emission (`VeriC.lean`)**: All 12 bit-level arithmetic kernels and 4 IEEE 802.3 CRC32 slicing tables (`VERIC_CRC32_T0..T3`) are generated directly from the verified Lean ASTs (`lake exe veric_emit --emit-c c_src/veric_emitted.h`), and CI verifies `diff -u` byte-for-byte parity on every commit.
3. **Zero-Dependency C99 ABI + Python `ctypes` Bindings**: Compiles cleanly into `libveric_kernels.so` with only libc, verified across `614,536` differential test cases (`bench_suite --verify-all`) plus `200,016+` ASan+UBSan tests.

## Verified Kernels & Measured Performance (`gcc -std=c99 -O3`)

Measured with `hyperfine --warmup 2 --runs 5` on Ubuntu 24.04 (`x86_64`) comparing the textbook reference implementation (`--ref`) against the formally verified optimized implementation (`--opt`):

| Kernel | Lean 4.36.0 Module | Key Universal Equivalence Theorems | Measured Speedup (`-O3`) |
| :--- | :--- | :--- | :---: |
| **Popcount64 SWAR** | [`PopcountSWAR.lean`](lean/VeriCKernels/PopcountSWAR.lean) | `popcount64_swar_ir_equiv`, `popcount64_swar_opt_equiv` | **23.7×** (`35.9 ms`) |
| **BitRev64 SWAR** | [`BitRev64.lean`](lean/VeriCKernels/BitRev64.lean) | `bitrev64_swar_bit`, `bitrev64_swar_equiv`, `bitrev64_swar_ir_equiv` | Branchless 64-bit SWAR |
| **Magic Unsigned Div/Mod** (`7, 10, 37, 60, 251`) | [`MagicDiv.lean`](lean/VeriCKernels/MagicDiv.lean) | `div{7,10,37,60,251}_ir_equiv`, `mod{7,10,37,60,251}_ir_equiv` (incl. 33-bit add-shift carry!) | **4.8×** (`63.5 ms`) |
| **IEEE 802.3 CRC32 Slicing-by-4** | [`CRC32Slicing.lean`](lean/VeriCKernels/CRC32Slicing.lean) | `stepN_xor`, `byteOpt_equiv`, `slice4Step_equiv`, `crc32_slice4_equiv` | **7.6×** (`22.9 ms`) |
| **Fast-Doubling Fibonacci Mod $m$** | [`FastFibMod.lean`](lean/VeriCKernels/FastFibMod.lean) | `powMod_opt_equiv`, `fibMod_opt_equiv` | **289.1×** (`3.0 ms`) |
| **LEB128 / Varint32 Codec** | [`VarintCodec.lean`](lean/VeriCKernels/VarintCodec.lean) | `encodeVarint32_opt_equiv`, `decodeVarint32_opt_equiv`, `varint32_roundtrip` | **2.7×** (`8.4 ms`) |
| **Exact Polygon Winding Number** | [`WindingNumber.lean`](lean/VeriCKernels/WindingNumber.lean) | `winding_zero_left_of_closed`, `winding_zero_outside_y_or_right`, `winding_opt_equiv` | **8.1×** (`1.2 ms`) |
| **Polyline Self-Intersection Sweep** | [`SelfIntersection.lean`](lean/VeriCKernels/SelfIntersection.lean) | `aabb_disjoint_no_proper_intersect`, `scanAgainstSweep_equiv`, `countPairsSweep_equiv` | Exact AABB sweep-line (`i64`/`f64`) |
| **64-bit 4-Band SimHash Near-Dup Dedup** | [`HammingDedup.lean`](lean/VeriCKernels/HammingDedup.lean) | `hamming_band_pigeonhole_4`, `sharesBand16_of_hamming_le3`, `nearDupsOpt_equiv` | Zero-FN exact $d_H \le 3$ |

## Quick Reproduction

```bash
# 1. Build pure-core Lean 4.36.0 proofs (zero Mathlib, ~20s)
make lean

# 2. Audit #print axioms across all 34 universal equivalence theorems
make axioms

# 3. Verify byte-for-byte Lean AST -> c_src/veric_emitted.h parity
make check-emit

# 4. Build libveric_kernels.so + run ASan/UBSan + 614,536 diff tests + Python ctypes check
make lib test
```

## Verification Scope & Honesty Note

- **What Lean 4 proves**: Bit-exact universal equivalence of the 12 emitted C99 IR functions (`VeriC.lean` ASTs) + 4 CRC32 slicing tables (`VERIC_CRC32_T0..T3`), plus exact mathematical equivalence of the integer sweep-line pruning, 4-band SimHash pigeonhole guarantee, varint roundtrip, winding-number culling, and fast-doubling recurrence.
- **What ASan/UBSan + Differential Testing verify (separate from Lean)**: The surrounding hand-written C99 buffer loops and wrappers in `c_src/veric_kernels.c` (memory allocation, byte-slice CRC32 loop, UTF-8 tokenization, `double` geometry wrapper) are checked via `gcc -Wall -Wextra -Werror -fsanitize=address,undefined` and differential tests against naive reference implementations (`c_src/test_sanitizers.c`, `c_src/bench_suite.c`).
- **CRC32 Positioning**: The reported `7.6×` figure compares portable scalar slicing-by-4 against the bit-by-bit textbook reference implementation (`--ref crc32`). It is intended as a **zero-dependency, formally-table-verified C99 fallback**, **not** a replacement for production hardware-accelerated libraries such as `zlib` or `libdeflate` (which leverage SIMD / `PCLMULQDQ` and achieve much higher throughput on real workloads).
- **Floating-Point Geometry Caveat**: `ke_count_self_intersections_f64` compares orientation signs directly (avoiding `d1 * d2` product underflow at scales such as `1e-90`), but standard IEEE 754 `double` orientation predicates are not exact for all extreme inputs; use `ke_count_self_intersections_i64` (exact `__int128` cross-products) when exact integer predicates are required.

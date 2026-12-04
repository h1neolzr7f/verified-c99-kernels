"""Zero-dependency Python ctypes bindings for libveric_kernels.so."""
from __future__ import annotations

import ctypes
import subprocess
from pathlib import Path
from typing import Sequence

ROOT = Path(__file__).resolve().parent.parent
SO_PATH = ROOT / "build" / "libveric_kernels.so"


def _load_lib() -> ctypes.CDLL:
    if not SO_PATH.exists():
        SO_PATH.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            [
                "gcc", "-std=c99", "-O3", "-fPIC", "-shared",
                "-Wall", "-Wextra", "-Werror",
                str(ROOT / "c_src" / "veric_kernels.c"),
                "-o", str(SO_PATH),
            ],
            check=True,
        )
    lib = ctypes.CDLL(str(SO_PATH))
    lib.ke_popcount64.argtypes = [ctypes.c_uint64]
    lib.ke_popcount64.restype = ctypes.c_uint64
    lib.ke_bitrev64.argtypes = [ctypes.c_uint64]
    lib.ke_bitrev64.restype = ctypes.c_uint64
    lib.ke_crc32_slice4.argtypes = [ctypes.c_char_p, ctypes.c_size_t]
    lib.ke_crc32_slice4.restype = ctypes.c_uint32
    lib.ke_count_self_intersections_f64.argtypes = [
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_size_t,
        ctypes.c_int,
    ]
    lib.ke_count_self_intersections_f64.restype = ctypes.c_int64
    lib.ke_simhash64_text.argtypes = [ctypes.c_char_p, ctypes.c_size_t]
    lib.ke_simhash64_text.restype = ctypes.c_uint64
    return lib


_LIB = _load_lib()


def popcount64(x: int) -> int:
    return int(_LIB.ke_popcount64(x & 0xFFFFFFFFFFFFFFFF))


def bitrev64(x: int) -> int:
    return int(_LIB.ke_bitrev64(x & 0xFFFFFFFFFFFFFFFF))


def crc32(data: bytes) -> int:
    return int(_LIB.ke_crc32_slice4(data, len(data)))


def count_polyline_self_intersections(xs: Sequence[float], ys: Sequence[float], closed: bool = False) -> int:
    n = len(xs)
    assert n == len(ys)
    flat: list[float] = []
    for x, y in zip(xs, ys):
        flat.append(float(x))
        flat.append(float(y))
    arr = (ctypes.c_double * (2 * n))(*flat)
    return int(_LIB.ke_count_self_intersections_f64(arr, n, 1 if closed else 0))


def simhash64_text(text: str) -> int:
    b = text.encode("utf-8")
    return int(_LIB.ke_simhash64_text(b, len(b)))


if __name__ == "__main__":
    import zlib

    for v in (0, 1, 0xFFFFFFFFFFFFFFFF, 0x0123456789ABCDEF):
        assert popcount64(v) == bin(v).count("1")
        assert bitrev64(bitrev64(v)) == v
    payload = b"verified-c99-kernels: Lean 4.36.0 -> C99!"
    assert crc32(payload) == (zlib.crc32(payload) & 0xFFFFFFFF)
    # Bowtie polyline has exactly 1 self-intersection
    assert count_polyline_self_intersections([0.0, 2.0, 2.0, 0.0], [0.0, 2.0, 0.0, 2.0]) == 1
    assert simhash64_text("Lean 4 verified C99 kernels") == simhash64_text("Lean 4 verified C99 kernels")
    print("[PASS] Python ctypes self-test passed for popcount64, bitrev64, crc32, self_intersections, simhash64!")

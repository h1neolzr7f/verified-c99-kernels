import VeriCKernels

/-!
# VeriCKernels.BenchMain — Certified C99 Emitter & Lean 4 Runtime Benchmark Runner

Modes:
  lean_bench --emit-c <out_header.h>
    Emits verified C99 kernels & lookup tables directly from Lean-proved `VeriC` ASTs
    and `CRC32Slicing.T0..T3` definitions (zero manual transcription!).

  lean_bench --bench <popcount|magicdiv|crc32|fibmod|varint|winding>
    Executes the optimized Lean 4 kernels on the exact same workload sizes as our C99
    `hyperfine` suite so we empirically measure Lean runtime vs Verified Native C99.
-/

open VeriCKernels.VeriC
open VeriCKernels.MagicDiv
open VeriCKernels.PopcountSWAR
open VeriCKernels.CRC32Slicing
open VeriCKernels.FastFibMod
open VeriCKernels.VarintCodec
open VeriCKernels.WindingNumber
open VeriCKernels.BitRev64

def emitVerifiedHeader : String :=
  let banner :=
    "/* AUTO-GENERATED DIRECTLY BY LEAN 4.36.0 (`VeriCKernels.VeriC`)\n" ++
    " * Every function and table below was emitted directly from a Lean 4 AST/definition\n" ++
    " * with a machine-checked universal equivalence proof (zero sorry, zero native_decide).\n" ++
    " */\n" ++
    "#ifndef VERIC_KERNELS_VERIC_EMITTED_H\n" ++
    "#define VERIC_KERNELS_VERIC_EMITTED_H\n\n" ++
    "#include <stdint.h>\n" ++
    "#include <stddef.h>\n\n"
  let fns :=
    emitFn64 "veric_popcount64_swar" popcount64_swar_ir ++ "\n" ++
    emitFn64 "veric_bitrev64_swar" bitrev64_swar_ir ++ "\n" ++
    emitFn32 "veric_div10_magic" div10_ir ++ "\n" ++
    emitFn32 "veric_mod10_magic" mod10_ir ++ "\n" ++
    emitFn32 "veric_div60_magic" div60_ir ++ "\n" ++
    emitFn32 "veric_mod60_magic" mod60_ir ++ "\n" ++
    emitFn32 "veric_div251_magic" div251_ir ++ "\n" ++
    emitFn32 "veric_mod251_magic" mod251_ir ++ "\n" ++
    emitFn32 "veric_div7_magic" div7_ir ++ "\n" ++
    emitFn32 "veric_mod7_magic" mod7_ir ++ "\n" ++
    emitFn32 "veric_div37_magic" div37_ir ++ "\n" ++
    emitFn32 "veric_mod37_magic" mod37_ir ++ "\n"
  let tables :=
    emitUInt32Table "VERIC_CRC32_T0" 256 T0 ++ "\n" ++
    emitUInt32Table "VERIC_CRC32_T1" 256 T1 ++ "\n" ++
    emitUInt32Table "VERIC_CRC32_T2" 256 T2 ++ "\n" ++
    emitUInt32Table "VERIC_CRC32_T3" 256 T3 ++ "\n"
  banner ++ fns ++ tables ++ "#endif /* VERIC_KERNELS_VERIC_EMITTED_H */\n"

/-- Fast Lean-native Slicing-by-4 over `ByteArray` using precomputed `tbl0..tbl3`. -/
def crc32Slice4ByteArray (initCrc : UInt32) (buf : ByteArray) : UInt32 := Id.run do
  let n := buf.size
  let mut crc : UInt32 := initCrc
  let mut i : Nat := 0
  while i + 4 ≤ n do
    let b0 := (buf.get! i).toUInt32
    let b1 := (buf.get! (i + 1)).toUInt32
    let b2 := (buf.get! (i + 2)).toUInt32
    let b3 := (buf.get! (i + 3)).toUInt32
    let w : UInt32 := crc ^^^ (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
    crc :=
      tbl3.getD (w &&& 0xFF).toNat 0 ^^^
      tbl2.getD ((w >>> 8) &&& 0xFF).toNat 0 ^^^
      tbl1.getD ((w >>> 16) &&& 0xFF).toNat 0 ^^^
      tbl0.getD ((w >>> 24) &&& 0xFF).toNat 0
    i := i + 4
  while i < n do
    let b := (buf.get! i).toUInt32
    crc := (crc >>> 8) ^^^ tbl0.getD ((crc ^^^ b) &&& 0xFF).toNat 0
    i := i + 1
  return crc ^^^ 0xFFFFFFFF

/-- Deterministic 64-bit splitmix/xorshift PRNG matching C benchmark exactly. -/
@[inline] def lcg64 (s : UInt64) : UInt64 :=
  s * 6364136223846793005 + 1442695040888963407

def benchPopcount : IO Unit := do
  let n : Nat := 20000000
  let mut s : UInt64 := 0x123456789abcdef0
  let mut acc : UInt64 := 0
  for _ in [0:n] do
    s := lcg64 s
    acc := acc + popcount64_swar_opt s
  IO.println s!"lean_popcount={acc}"

def benchMagicDiv : IO Unit := do
  let n : Nat := 30000000
  let mut s : UInt64 := 0x9e3779b97f4a7c15
  let mut acc : UInt64 := 0
  for _ in [0:n] do
    s := lcg64 s
    let x : UInt32 := (s >>> 32).toUInt32
    acc := acc + (mod251_opt x).toUInt64 + (div10_opt x).toUInt64 + (mod60_opt x).toUInt64
  IO.println s!"lean_magicdiv={acc}"

def benchCRC32 : IO Unit := do
  let sz : Nat := 1048576 -- 1 MiB buffer x 20 passes = 20 MiB
  let mut buf := ByteArray.emptyWithCapacity sz
  let mut s : UInt64 := 0xfeedfacecafebeef
  for _ in [0:sz] do
    s := lcg64 s
    buf := buf.push ((s >>> 56).toUInt8)
  let mut acc : UInt32 := 0
  for p in [0:21] do
    acc := acc ^^^ crc32Slice4ByteArray (0xFFFFFFFF ^^^ UInt32.ofNat p) buf
  IO.println s!"lean_crc32={acc}"

def benchFibMod : IO Unit := do
  let m : Nat := 1000000007
  let mut acc : Nat := 0
  for i in [0:5000] do
    let n : Nat := 100000 + i * 17
    acc := (acc + fibMod_opt n m) % m
  IO.println s!"lean_fibmod={acc}"

def benchVarint : IO Unit := do
  let n : Nat := 2000000
  let mut s : UInt64 := 0x243f6a8885a308d3
  let mut acc : UInt64 := 0
  for _ in [0:n] do
    s := lcg64 s
    let x : UInt32 := (s >>> 32).toUInt32
    let enc := encodeVarint32_opt x
    match decodeVarint32_opt enc with
    | some (v, _) => acc := acc + v.toUInt64
    | none        => acc := acc
  IO.println s!"lean_varint={acc}"

def makeStarPolygon : List Edge × AABB :=
  -- 32-edge closed star polygon centered at (500, 500), radius ~80 inside a 1024x1024 canvas
  let verts : Array (Int × Int) := #[
    (580, 500), (540, 515), (569, 540), (534, 534),
    (540, 569), (515, 540), (500, 580), (485, 540),
    (460, 569), (466, 534), (431, 540), (460, 515),
    (420, 500), (460, 485), (431, 460), (466, 466),
    (460, 431), (485, 460), (500, 420), (515, 460),
    (540, 431), (534, 466), (569, 460), (540, 485),
    (575, 492), (550, 496), (578, 498), (555, 500),
    (578, 502), (550, 504), (575, 508), (560, 503)
  ]
  let m := verts.size
  let edges := (List.range m).map fun i =>
    let p0 := verts.getD i (0, 0)
    let p1 := verts.getD ((i + 1) % m) (0, 0)
    { x0 := p0.1, y0 := p0.2, x1 := p1.1, y1 := p1.2 : Edge }
  (edges, { minX := 420, maxX := 580, minY := 420, maxY := 580 })

def benchWinding : IO Unit := do
  let (edges, bbox) := makeStarPolygon
  let mut inside : Int := 0
  for py in [0:512] do
    for px in [0:512] do
      let w := winding_opt bbox edges (Int.ofNat (px * 2)) (Int.ofNat (py * 2))
      if w != 0 then inside := inside + 1
  IO.println s!"lean_winding={inside}"

def main (args : List String) : IO Unit := do
  match args with
  | ["--emit-c", outPath] =>
      IO.FS.writeFile outPath emitVerifiedHeader
      IO.println s!"Emitted verified C99 header to {outPath}"
  | ["--bench", "popcount"] => benchPopcount
  | ["--bench", "magicdiv"] => benchMagicDiv
  | ["--bench", "crc32"]    => benchCRC32
  | ["--bench", "fibmod"]   => benchFibMod
  | ["--bench", "varint"]   => benchVarint
  | ["--bench", "winding"]  => benchWinding
  | _ =>
      IO.eprintln "Usage: lean_bench --emit-c <path> | --bench <popcount|magicdiv|crc32|fibmod|varint|winding>"
      IO.Process.exit 1

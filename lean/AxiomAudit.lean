import VeriCKernels

/-!
# VeriCKernels Axiom Audit

Prints `#print axioms` for EVERY headline universal equivalence theorem across all 6 verified
kernels to certify zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, and standard
Lean axioms only.
-/

#print axioms VeriCKernels.MagicDiv.div10_ir_equiv
#print axioms VeriCKernels.MagicDiv.mod10_ir_equiv
#print axioms VeriCKernels.MagicDiv.div60_ir_equiv
#print axioms VeriCKernels.MagicDiv.mod60_ir_equiv
#print axioms VeriCKernels.MagicDiv.div251_ir_equiv
#print axioms VeriCKernels.MagicDiv.mod251_ir_equiv

#print axioms VeriCKernels.PopcountSWAR.popcount64_swar_ir_equiv
#print axioms VeriCKernels.PopcountSWAR.popcount64_swar_opt_equiv

#print axioms VeriCKernels.CRC32Slicing.stepN_xor
#print axioms VeriCKernels.CRC32Slicing.byteOpt_equiv
#print axioms VeriCKernels.CRC32Slicing.slice4Step_equiv
#print axioms VeriCKernels.CRC32Slicing.crc32_slice4_equiv

#print axioms VeriCKernels.FastFibMod.powMod_opt_equiv
#print axioms VeriCKernels.FastFibMod.fibMod_opt_equiv

#print axioms VeriCKernels.VarintCodec.encodeVarint32_opt_equiv
#print axioms VeriCKernels.VarintCodec.decodeVarint32_opt_equiv
#print axioms VeriCKernels.VarintCodec.varint32_roundtrip

#print axioms VeriCKernels.WindingNumber.winding_zero_left_of_closed
#print axioms VeriCKernels.WindingNumber.winding_zero_outside_y_or_right
#print axioms VeriCKernels.WindingNumber.winding_opt_equiv

#print axioms VeriCKernels.MagicDiv.div7_ir_equiv
#print axioms VeriCKernels.MagicDiv.mod7_ir_equiv
#print axioms VeriCKernels.MagicDiv.div37_ir_equiv
#print axioms VeriCKernels.MagicDiv.mod37_ir_equiv

#print axioms VeriCKernels.SelfIntersection.aabb_disjoint_no_proper_intersect
#print axioms VeriCKernels.SelfIntersection.pairHitOpt_equiv
#print axioms VeriCKernels.SelfIntersection.scanAgainstSweep_equiv
#print axioms VeriCKernels.SelfIntersection.countPairsSweep_equiv

#print axioms VeriCKernels.HammingDedup.hamming_band_pigeonhole_4
#print axioms VeriCKernels.HammingDedup.sharesBand16_of_hamming_le3
#print axioms VeriCKernels.HammingDedup.nearDupsOpt_equiv

#print axioms VeriCKernels.BitRev64.bitrev64_swar_bit
#print axioms VeriCKernels.BitRev64.bitrev64_swar_equiv
#print axioms VeriCKernels.BitRev64.bitrev64_swar_ir_equiv

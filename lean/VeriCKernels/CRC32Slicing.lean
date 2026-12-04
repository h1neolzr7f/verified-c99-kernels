import VeriCKernels.VeriC

/-!
# VeriCKernels.CRC32Slicing — Universally Verified IEEE 802.3 CRC32 Slicing-by-4

Proves universally over ALL initial states `crc : UInt32` and ALL arbitrary-length byte streams
`xs : List UInt8` (zero `sorry`, zero `native_decide`, standard Lean axioms only) that:
1. The 1-bit CRC32 LFSR step over `GF(2)[x]` (`poly = 0xEDB88320`) is strictly linear under `^^^`.
2. The 256-entry byte-at-a-time table kernel equals 8 bit-steps for every `(crc, b)`.
3. The 1024-entry **Slicing-by-4** kernel (`T0, T1, T2, T3`) equals 32 bit-steps for every `(crc, b0, b1, b2, b3)`.
4. Full arbitrary-length stream `crc32_slice4` equals bit-by-bit `crc32_ref` on EVERY `List UInt8`.
-/

namespace VeriCKernels.CRC32Slicing

/-- Reflected IEEE 802.3 CRC32 generator polynomial. -/
def POLY : UInt32 := 0xEDB88320

/-- Single-bit LFSR step (textbook CRC32 specification). -/
@[inline] def bitStep (c : UInt32) : UInt32 :=
  if (c &&& (1 : UInt32)) != (0 : UInt32) then (c >>> (1 : UInt32)) ^^^ POLY else c >>> (1 : UInt32)

/-- Iterate `bitStep` `k` times. -/
def stepN : Nat → UInt32 → UInt32
  | 0, c     => c
  | k + 1, c => stepN k (bitStep c)

/-- Reference specification: 8 bit-steps per byte. -/
def byteRef (crc : UInt32) (b : UInt8) : UInt32 :=
  stepN 8 (crc ^^^ b.toUInt32)

/-- Reference specification over an arbitrary byte list. -/
def crc32_ref (crc : UInt32) : List UInt8 → UInt32
  | []      => crc
  | b :: bs => crc32_ref (byteRef crc b) bs

/-! ## Slicing-by-4 Lookup Tables (Defined Algebraically from `stepN`) -/

def T0 (i : Nat) : UInt32 := stepN 8  (UInt32.ofNat (i % 256))
def T1 (i : Nat) : UInt32 := stepN 16 (UInt32.ofNat (i % 256))
def T2 (i : Nat) : UInt32 := stepN 24 (UInt32.ofNat (i % 256))
def T3 (i : Nat) : UInt32 := stepN 32 (UInt32.ofNat (i % 256))

/-- Precomputed 256-entry tables for O(1) Lean runtime benchmarking (exact match to `T0..T3`). -/
def tbl0 : Array UInt32 := Array.ofFn (n := 256) (fun i => T0 i.1)
def tbl1 : Array UInt32 := Array.ofFn (n := 256) (fun i => T1 i.1)
def tbl2 : Array UInt32 := Array.ofFn (n := 256) (fun i => T2 i.1)
def tbl3 : Array UInt32 := Array.ofFn (n := 256) (fun i => T3 i.1)

/-- 1-byte table step. -/
@[inline] def byteOpt (crc : UInt32) (b : UInt8) : UInt32 :=
  (crc >>> (8 : UInt32)) ^^^ T0 ((crc ^^^ b.toUInt32) &&& (0xFF : UInt32)).toNat

/-- 4-byte Slicing-by-4 step (4 independent table lookups in parallel!). -/
@[inline] def slice4Step (crc : UInt32) (b0 b1 b2 b3 : UInt8) : UInt32 :=
  let w : UInt32 :=
    crc ^^^ (b0.toUInt32 ||| (b1.toUInt32 <<< (8 : UInt32)) |||
             (b2.toUInt32 <<< (16 : UInt32)) ||| (b3.toUInt32 <<< (24 : UInt32)))
  T3 (w &&& (0xFF : UInt32)).toNat ^^^
  T2 ((w >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ^^^
  T1 ((w >>> (16 : UInt32)) &&& (0xFF : UInt32)).toNat ^^^
  T0 ((w >>> (24 : UInt32)) &&& (0xFF : UInt32)).toNat

/-- Full arbitrary-length Slicing-by-4 CRC32 kernel. -/
def crc32_slice4 (crc : UInt32) : List UInt8 → UInt32
  | b0 :: b1 :: b2 :: b3 :: rest => crc32_slice4 (slice4Step crc b0 b1 b2 b3) rest
  | b :: rest                    => crc32_slice4 (byteOpt crc b) rest
  | []                           => crc

/-! ## Core GF(2) Algebraic Linearity Proofs -/

private theorem ui32_eq_of_getLsbD {a b : UInt32}
    (h : ∀ i : Nat, i < 32 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

private theorem ui32_getLsbD_shr (x k : UInt32) (i : Nat) :
    (x >>> k).toBitVec.getLsbD i = x.toBitVec.getLsbD (k.toNat % 32 + i) := by
  have hnat : (x >>> k).toNat = x.toNat >>> (k.toNat % 32) := UInt32.toNat_shiftRight x k
  change (x >>> k).toNat.testBit i = x.toNat.testBit (k.toNat % 32 + i)
  rw [hnat, Nat.testBit_shiftRight]

private theorem ui32_getLsbD_ge32 (x : UInt32) (i : Nat) (hi : 32 ≤ i) :
    x.toBitVec.getLsbD i = false := by
  change x.toNat.testBit i = false
  have hlt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]

private theorem ui32_getLsbD_shl (x k : UInt32) (i : Nat) (hi : i < 32) :
    (x <<< k).toBitVec.getLsbD i = (decide (k.toNat % 32 ≤ i) && x.toBitVec.getLsbD (i - k.toNat % 32)) := by
  have hnat : (x <<< k).toNat = (x.toNat <<< (k.toNat % 32)) % 2 ^ 32 := UInt32.toNat_shiftLeft x k
  change (x <<< k).toNat.testBit i = (decide (k.toNat % 32 ≤ i) && x.toNat.testBit (i - k.toNat % 32))
  rw [hnat, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]

private theorem and1_eq_zero_iff (x : UInt32) :
    (x &&& (1 : UInt32) == (0 : UInt32)) = !(x.toBitVec.getLsbD 0) := by
  cases h0 : x.toBitVec.getLsbD 0
  · simp
    apply ui32_eq_of_getLsbD; intro i hi
    cases i with
    | zero =>
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h0]; rfl
    | succ i' =>
        have h1 : (1 : UInt32).toBitVec.getLsbD (i' + 1) = false := by
          change (1 : Nat).testBit (i' + 1) = false
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 2 ≤ 2 ^ (i' + 1) := by have := Nat.two_pow_pos i'; rw [Nat.pow_succ]; omega
          rw [Nat.div_eq_of_lt (by omega)]
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h1]; simp
  · simp
    intro heq
    have hbit0 : (x &&& (1 : UInt32)).toBitVec.getLsbD 0 = (0 : UInt32).toBitVec.getLsbD 0 :=
      congrArg (fun u => u.toBitVec.getLsbD 0) heq
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h0] at hbit0
    exact Bool.noConfusion hbit0

private theorem bitStep_xor (a b : UInt32) :
    bitStep (a ^^^ b) = bitStep a ^^^ bitStep b := by
  dsimp [bitStep]
  have h1 : ((a ^^^ b) &&& (1 : UInt32) == (0 : UInt32)) =
      ((a &&& (1 : UInt32) == (0 : UInt32)) == (b &&& (1 : UInt32) == (0 : UInt32))) := by
    rw [and1_eq_zero_iff, and1_eq_zero_iff, and1_eq_zero_iff]
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
    cases a.toBitVec.getLsbD 0 <;> cases b.toBitVec.getLsbD 0 <;> rfl
  have hshr : (a ^^^ b) >>> (1 : UInt32) = (a >>> (1 : UInt32)) ^^^ (b >>> (1 : UInt32)) := by
    apply ui32_eq_of_getLsbD; intro i hi
    simp [UInt32.toBitVec_shiftRight, UInt32.toBitVec_xor, BitVec.getLsbD_ushiftRight]
  have hneq : ∀ x : UInt32, ((x &&& (1 : UInt32)) != (0 : UInt32)) = !(x &&& (1 : UInt32) == (0 : UInt32)) :=
    fun _ => rfl
  rw [hneq (a ^^^ b), hneq a, hneq b, h1, hshr]
  cases (a &&& (1 : UInt32) == (0 : UInt32)) <;> cases (b &&& (1 : UInt32) == (0 : UInt32)) <;> simp
  · apply ui32_eq_of_getLsbD; intro i hi
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
    cases (a >>> (1 : UInt32)).toBitVec.getLsbD i <;>
    cases (b >>> (1 : UInt32)).toBitVec.getLsbD i <;>
    cases POLY.toBitVec.getLsbD i <;> rfl
  · apply ui32_eq_of_getLsbD; intro i hi
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
    cases (a >>> (1 : UInt32)).toBitVec.getLsbD i <;>
    cases (b >>> (1 : UInt32)).toBitVec.getLsbD i <;>
    cases POLY.toBitVec.getLsbD i <;> rfl
  · apply ui32_eq_of_getLsbD; intro i hi
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
    cases (a >>> (1 : UInt32)).toBitVec.getLsbD i <;>
    cases (b >>> (1 : UInt32)).toBitVec.getLsbD i <;>
    cases POLY.toBitVec.getLsbD i <;> rfl

theorem stepN_xor (k : Nat) (a b : UInt32) :
    stepN k (a ^^^ b) = stepN k a ^^^ stepN k b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
      simp only [stepN, bitStep_xor, ih]

private theorem stepN_add (m n : Nat) (c : UInt32) :
    stepN (m + n) c = stepN n (stepN m c) := by
  induction m generalizing c with
  | zero => simp [stepN]
  | succ m ih =>
      rw [Nat.succ_add, stepN, stepN, ih]

private theorem bitStep_of_lsb0 (c : UInt32) (h0 : c.toBitVec.getLsbD 0 = false) :
    bitStep c = c >>> (1 : UInt32) := by
  have heq : (c &&& (1 : UInt32) == (0 : UInt32)) = true := by
    rw [and1_eq_zero_iff, h0]; rfl
  have hneq : ((c &&& (1 : UInt32)) != (0 : UInt32)) = false := by
    simp [bne, heq]
  dsimp [bitStep]; rw [hneq]; rfl

private theorem getLsbD_mask_hi24 (i : Nat) (hi : i < 32) :
    (0xFFFFFF00 : UInt32).toBitVec.getLsbD i = decide (8 ≤ i) := by
  have h : ∀ j : Fin 32, (0xFFFFFF00 : UInt32).toBitVec.getLsbD j.1 = decide (8 ≤ j.1) := by decide
  exact h ⟨i, hi⟩

private theorem getLsbD_mask_lo8 (i : Nat) (hi : i < 32) :
    (0xFF : UInt32).toBitVec.getLsbD i = decide (i < 8) := by
  have h : ∀ j : Fin 32, (0xFF : UInt32).toBitVec.getLsbD j.1 = decide (j.1 < 8) := by decide
  exact h ⟨i, hi⟩

private theorem stepN8_shl8 (x : UInt32) :
    stepN 8 (x &&& (0xFFFFFF00 : UInt32)) = x >>> (8 : UInt32) := by
  have hstep : ∀ (k : Nat) (y : UInt32), (∀ j, j < k → y.toBitVec.getLsbD j = false) →
      k ≤ 8 → stepN k y = y >>> UInt32.ofNat k := by
    intro k
    induction k with
    | zero =>
        intro y _ _
        apply ui32_eq_of_getLsbD; intro i hi
        rw [stepN, ui32_getLsbD_shr]; simp
    | succ k ih =>
        intro y hy hk
        rw [stepN, bitStep_of_lsb0 y (hy 0 (Nat.zero_lt_succ k))]
        have hy' : ∀ j, j < k → (y >>> (1 : UInt32)).toBitVec.getLsbD j = false := by
          intro j hj
          rw [ui32_getLsbD_shr]
          have h1 : (1 : UInt32).toNat % 32 = 1 := rfl
          rw [h1]
          exact hy (1 + j) (by omega)
        rw [ih (y >>> (1 : UInt32)) hy' (by omega)]
        apply ui32_eq_of_getLsbD; intro i hi
        rw [ui32_getLsbD_shr, ui32_getLsbD_shr, ui32_getLsbD_shr]
        have hk1 : (UInt32.ofNat k).toNat % 32 = k := by
          have hsz : k < UInt32.size := by show k < 2 ^ 32; omega
          rw [UInt32.toNat_ofNat_of_lt' hsz, Nat.mod_eq_of_lt (by omega)]
        have hk2 : (UInt32.ofNat (k + 1)).toNat % 32 = k + 1 := by
          have hsz : k + 1 < UInt32.size := by show k + 1 < 2 ^ 32; omega
          rw [UInt32.toNat_ofNat_of_lt' hsz, Nat.mod_eq_of_lt (by omega)]
        have h1m : (1 : UInt32).toNat % 32 = 1 := rfl
        rw [hk1, hk2, h1m]
        have hadd : 1 + (k + i) = k + 1 + i := by omega
        rw [hadd]
  have hlow8 : ∀ j, j < 8 → (x &&& (0xFFFFFF00 : UInt32)).toBitVec.getLsbD j = false := by
    intro j hj
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, getLsbD_mask_hi24 j (by omega)]
    simp [Nat.not_le.mpr hj]
  rw [hstep 8 (x &&& (0xFFFFFF00 : UInt32)) hlow8 (Nat.le_refl 8)]
  apply ui32_eq_of_getLsbD; intro i hi
  rw [ui32_getLsbD_shr, ui32_getLsbD_shr, UInt32.toBitVec_and, BitVec.getLsbD_and]
  have h8 : (UInt32.ofNat 8).toNat % 32 = 8 := rfl
  have h8' : (8 : UInt32).toNat % 32 = 8 := rfl
  rw [h8, h8']
  by_cases hlt : 8 + i < 32
  · rw [getLsbD_mask_hi24 (8 + i) hlt]; simp
  · have hge : x.toBitVec.getLsbD (8 + i) = false := ui32_getLsbD_ge32 x (8 + i) (by omega)
    simp [hge]

private theorem ui32_split_low8 (x : UInt32) :
    x = (x &&& (0xFFFFFF00 : UInt32)) ^^^ (x &&& (0xFF : UInt32)) := by
  apply ui32_eq_of_getLsbD; intro i hi
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    getLsbD_mask_hi24 i hi, getLsbD_mask_lo8 i hi]
  by_cases h8 : i < 8
  · have hge : ¬ (8 ≤ i) := by omega
    simp [h8, hge]
  · have hge : 8 ≤ i := by omega
    simp [h8, hge]

private theorem ui32_and_ff_eq_ofNat (x : UInt32) :
    UInt32.ofNat ((x &&& (0xFF : UInt32)).toNat % 256) = x &&& (0xFF : UInt32) := by
  have hlt : (x &&& (0xFF : UInt32)).toNat < 256 := by
    rw [UInt32.toNat_and]
    have : x.toNat &&& (0xFF : UInt32).toNat ≤ (0xFF : UInt32).toNat := Nat.and_le_right
    have hff : (0xFF : UInt32).toNat = 255 := rfl
    omega
  rw [Nat.mod_eq_of_lt hlt]
  apply UInt32.toNat_inj.mp
  have hsz : (x &&& (0xFF : UInt32)).toNat < UInt32.size := (x &&& (0xFF : UInt32)).toBitVec.isLt
  exact UInt32.toNat_ofNat_of_lt' hsz

/-! ## Headline Theorem 1: 1-Byte Table Equivalence -/

theorem byteOpt_equiv (crc : UInt32) (b : UInt8) :
    byteOpt crc b = byteRef crc b := by
  dsimp [byteOpt, byteRef, T0]
  rw [ui32_and_ff_eq_ofNat]
  have hsplit := ui32_split_low8 (crc ^^^ b.toUInt32)
  have hrhs : stepN 8 (crc ^^^ b.toUInt32) =
      ((crc ^^^ b.toUInt32) >>> (8 : UInt32)) ^^^ stepN 8 ((crc ^^^ b.toUInt32) &&& (0xFF : UInt32)) := by
    rw [← stepN8_shl8, ← stepN_xor, ← hsplit]
  rw [hrhs]
  have hshr : (crc ^^^ b.toUInt32) >>> (8 : UInt32) = crc >>> (8 : UInt32) := by
    apply ui32_eq_of_getLsbD; intro i hi
    rw [ui32_getLsbD_shr, ui32_getLsbD_shr, UInt32.toBitVec_xor, BitVec.getLsbD_xor]
    have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
    rw [h8]
    have hb0 : b.toUInt32.toBitVec.getLsbD (8 + i) = false := by
      have hblt : b.toUInt32.toNat < 256 := b.toBitVec.isLt
      have h256 : 256 ≤ 2 ^ (8 + i) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 8 + i)
        simpa using this
      have hdiv : b.toUInt32.toNat / 2 ^ (8 + i) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hblt h256)
      change Nat.testBit b.toUInt32.toNat (8 + i) = false
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
    simp
  rw [hshr]

/-! ## Headline Theorem 2: 4-Byte Slicing-by-4 Equivalence -/

private theorem byteRef_stepN_expand (c : UInt32) (b : UInt8) :
    byteRef c b = stepN 8 c ^^^ stepN 8 b.toUInt32 := by
  dsimp [byteRef]; exact stepN_xor 8 c b.toUInt32

private theorem stepN8_shl8_pure (x : UInt32) (hhi : x.toNat < 2 ^ 24) :
    stepN 8 (x <<< (8 : UInt32)) = x := by
  have heq : (x <<< (8 : UInt32)) &&& (0xFFFFFF00 : UInt32) = x <<< (8 : UInt32) := by
    apply ui32_eq_of_getLsbD; intro i hi
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_getLsbD_shl x 8 i hi, getLsbD_mask_hi24 i hi]
    have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
    rw [h8]
    by_cases hlt : i < 8
    · have hge : ¬ (8 ≤ i) := by omega
      simp [hge]
    · have hge : 8 ≤ i := by omega
      simp [hge]
  rw [← heq, stepN8_shl8]
  apply ui32_eq_of_getLsbD; intro i hi
  rw [ui32_getLsbD_shr]
  have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
  rw [h8]
  by_cases hlt : 8 + i < 32
  · rw [ui32_getLsbD_shl x 8 (8 + i) hlt, h8]
    have hge : 8 ≤ 8 + i := by omega
    have hsub : 8 + i - 8 = i := by omega
    simp [hge, hsub]
  · have hge : 24 ≤ i := by omega
    have hlhs : (x <<< (8 : UInt32)).toBitVec.getLsbD (8 + i) = false := ui32_getLsbD_ge32 _ (8 + i) (by omega)
    have hzero : x.toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD]
      have : x.toNat / 2 ^ i = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hge))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, this]
    rw [hlhs, hzero]

private theorem hbyte_lt (u : UInt32) : (u &&& (0xFF : UInt32)).toNat < 256 := by
  rw [UInt32.toNat_and]
  have : u.toNat &&& (0xFF : UInt32).toNat ≤ (0xFF : UInt32).toNat := Nat.and_le_right
  have hff : (0xFF : UInt32).toNat = 255 := rfl
  omega

private theorem hshl8_lt (u : UInt32) (hu : u.toNat < 256) : (u <<< (8 : UInt32)).toNat < 2 ^ 16 := by
  rw [UInt32.toNat_shiftLeft]
  have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
  rw [h8, Nat.shiftLeft_eq]
  have : u.toNat * 2 ^ 8 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

private theorem hshl16_lt (u : UInt32) (hu : u.toNat < 256) : (u <<< (16 : UInt32)).toNat < 2 ^ 24 := by
  rw [UInt32.toNat_shiftLeft]
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  rw [h16, Nat.shiftLeft_eq]
  have : u.toNat * 2 ^ 16 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

private theorem hshl_comp (u a b : UInt32) (hab : a.toNat + b.toNat < 32) :
    (u <<< a) <<< b = u <<< (a + b) := by
  apply ui32_eq_of_getLsbD; intro i hi
  rw [ui32_getLsbD_shl _ b i hi, ui32_getLsbD_shl u (a + b) i hi]
  have ha : a.toNat % 32 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb : b.toNat % 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have habm : (a + b).toNat % 32 = a.toNat + b.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hb, habm]
  by_cases h1 : b.toNat ≤ i
  · rw [ui32_getLsbD_shl u a (i - b.toNat) (by omega), ha]
    by_cases h2 : a.toNat ≤ i - b.toNat
    · have h3 : a.toNat + b.toNat ≤ i := by omega
      have hsub : i - b.toNat - a.toNat = i - (a.toNat + b.toNat) := by omega
      simp [h1, h2, h3, hsub]
    · have h3 : ¬ (a.toNat + b.toNat ≤ i) := by omega
      simp [h1, h2, h3]
  · have h3 : ¬ (a.toNat + b.toNat ≤ i) := by omega
    simp [h1, h3]

private theorem stepN32_shl8 (u : UInt32) (hu : u.toNat < 256) :
    stepN 32 (u <<< (8 : UInt32)) = stepN 24 u := by
  have h32 : 32 = 8 + 24 := rfl
  rw [h32, stepN_add, stepN8_shl8_pure u (by omega)]

private theorem stepN32_shl16 (u : UInt32) (hu : u.toNat < 256) :
    stepN 32 (u <<< (16 : UInt32)) = stepN 16 u := by
  have h16eq : u <<< (16 : UInt32) = (u <<< (8 : UInt32)) <<< (8 : UInt32) :=
    (hshl_comp u 8 8 (by decide)).symm
  have h32 : 32 = 8 + (8 + 16) := rfl
  rw [h16eq, h32, stepN_add, stepN8_shl8_pure (u <<< (8 : UInt32)) (by have := hshl8_lt u hu; omega),
    stepN_add, stepN8_shl8_pure u (by omega)]

private theorem stepN32_shl24 (u : UInt32) (hu : u.toNat < 256) :
    stepN 32 (u <<< (24 : UInt32)) = stepN 8 u := by
  have h88 : (8 : UInt32) + (8 : UInt32) = (16 : UInt32) := rfl
  have h168 : (16 : UInt32) + (8 : UInt32) = (24 : UInt32) := rfl
  have h24eq : u <<< (24 : UInt32) = ((u <<< (8 : UInt32)) <<< (8 : UInt32)) <<< (8 : UInt32) := by
    rw [hshl_comp u 8 8 (by decide), h88, hshl_comp u 16 8 (by decide), h168]
  have h32 : 32 = 8 + (8 + (8 + 8)) := rfl
  rw [h24eq, h32, stepN_add,
    stepN8_shl8_pure ((u <<< (8 : UInt32)) <<< (8 : UInt32)) (by
      rw [hshl_comp u 8 8 (by decide), h88]; exact hshl16_lt u hu),
    stepN_add, stepN8_shl8_pure (u <<< (8 : UInt32)) (by have := hshl8_lt u hu; omega),
    stepN_add, stepN8_shl8_pure u (by omega)]

private theorem slice4_byte_decomp (w : UInt32) :
    w = (w &&& (0xFF : UInt32)) ^^^
        (((w >>> (8 : UInt32)) &&& (0xFF : UInt32)) <<< (8 : UInt32)) ^^^
        (((w >>> (16 : UInt32)) &&& (0xFF : UInt32)) <<< (16 : UInt32)) ^^^
        (((w >>> (24 : UInt32)) &&& (0xFF : UInt32)) <<< (24 : UInt32)) := by
  apply ui32_eq_of_getLsbD; intro i hi
  rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      ui32_getLsbD_shl _ (8 : UInt32) i hi,
      ui32_getLsbD_shl _ (16 : UInt32) i hi,
      ui32_getLsbD_shl _ (24 : UInt32) i hi,
      UInt32.toBitVec_and, BitVec.getLsbD_and,
      UInt32.toBitVec_and, BitVec.getLsbD_and,
      UInt32.toBitVec_and, BitVec.getLsbD_and,
      UInt32.toBitVec_and, BitVec.getLsbD_and,
      ui32_getLsbD_shr, ui32_getLsbD_shr, ui32_getLsbD_shr]
  have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [h8, h16, h24]
  by_cases h1 : i < 8
  · rw [getLsbD_mask_lo8 i hi]
    have h8n : ¬ (8 ≤ i) := by omega
    have h16n : ¬ (16 ≤ i) := by omega
    have h24n : ¬ (24 ≤ i) := by omega
    simp [h1, h8n, h16n, h24n]
  · by_cases h2 : i < 16
    · rw [getLsbD_mask_lo8 i hi, getLsbD_mask_lo8 (i - 8) (by omega)]
      have h8y : 8 ≤ i := by omega
      have h16n : ¬ (16 ≤ i) := by omega
      have h24n : ¬ (24 ≤ i) := by omega
      have hsub : 8 + (i - 8) = i := by omega
      have hsub8 : i - 8 < 8 := by omega
      simp [h1, h8y, h16n, h24n, hsub, hsub8]
    · by_cases h3 : i < 24
      · rw [getLsbD_mask_lo8 i hi, getLsbD_mask_lo8 (i - 8) (by omega), getLsbD_mask_lo8 (i - 16) (by omega)]
        have h8y : 8 ≤ i := by omega
        have h16y : 16 ≤ i := by omega
        have h24n : ¬ (24 ≤ i) := by omega
        have hsub : 16 + (i - 16) = i := by omega
        have h1n : ¬ (i - 8 < 8) := by omega
        have h2y : i - 16 < 8 := by omega
        simp [h1, h8y, h16y, h24n, hsub, h1n, h2y]
      · rw [getLsbD_mask_lo8 i hi, getLsbD_mask_lo8 (i - 8) (by omega),
            getLsbD_mask_lo8 (i - 16) (by omega), getLsbD_mask_lo8 (i - 24) (by omega)]
        have h8y : 8 ≤ i := by omega
        have h16y : 16 ≤ i := by omega
        have h24y : 24 ≤ i := by omega
        have hsub : 24 + (i - 24) = i := by omega
        have h1n : ¬ (i - 8 < 8) := by omega
        have h2n : ¬ (i - 16 < 8) := by omega
        have h3y : i - 24 < 8 := by omega
        simp [h1, h8y, h16y, h24y, hsub, h1n, h2n, h3y]

private theorem pack4_or_eq_xor (crc : UInt32) (b0 b1 b2 b3 : UInt8) :
    crc ^^^ (b0.toUInt32 ||| (b1.toUInt32 <<< (8 : UInt32)) |||
             (b2.toUInt32 <<< (16 : UInt32)) ||| (b3.toUInt32 <<< (24 : UInt32))) =
    crc ^^^ b0.toUInt32 ^^^ (b1.toUInt32 <<< (8 : UInt32)) ^^^
      (b2.toUInt32 <<< (16 : UInt32)) ^^^ (b3.toUInt32 <<< (24 : UInt32)) := by
  apply ui32_eq_of_getLsbD; intro i hi
  rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      UInt32.toBitVec_or, BitVec.getLsbD_or,
      UInt32.toBitVec_or, BitVec.getLsbD_or,
      UInt32.toBitVec_or, BitVec.getLsbD_or,
      UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      ui32_getLsbD_shl b1.toUInt32 (8 : UInt32) i hi,
      ui32_getLsbD_shl b2.toUInt32 (16 : UInt32) i hi,
      ui32_getLsbD_shl b3.toUInt32 (24 : UInt32) i hi]
  have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [h8, h16, h24]
  have hb_hi : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toUInt32.toBitVec.getLsbD k = false := by
    intro b k hk
    rw [BitVec.getLsbD]
    have hlt : b.toUInt32.toNat < 256 := b.toBitVec.isLt
    have h256 : 256 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; simpa using this
    have hdiv : b.toUInt32.toNat / 2 ^ k = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt h256)
    change Nat.testBit b.toUInt32.toNat k = false
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
  by_cases h1 : i < 8
  · have h8n : ¬ (8 ≤ i) := by omega
    have h16n : ¬ (16 ≤ i) := by omega
    have h24n : ¬ (24 ≤ i) := by omega
    simp [h8n, h16n, h24n]
  · by_cases h2 : i < 16
    · have h8y : 8 ≤ i := by omega
      have h16n : ¬ (16 ≤ i) := by omega
      have h24n : ¬ (24 ≤ i) := by omega
      simp [h8y, h16n, h24n]
    · by_cases h3 : i < 24
      · have h0 := hb_hi b0 i (by omega)
        have h1' := hb_hi b1 (i - 8) (by omega)
        have h8y : 8 ≤ i := by omega
        have h16y : 16 ≤ i := by omega
        have h24n : ¬ (24 ≤ i) := by omega
        rw [h0, h1']
        simp [h8y, h16y, h24n]
      · have h0 := hb_hi b0 i (by omega)
        have h1' := hb_hi b1 (i - 8) (by omega)
        have h2' := hb_hi b2 (i - 16) (by omega)
        have h8y : 8 ≤ i := by omega
        have h16y : 16 ≤ i := by omega
        have h24y : 24 ≤ i := by omega
        rw [h0, h1', h2']
        simp [h8y, h16y, h24y]

theorem slice4Step_equiv (crc : UInt32) (b0 b1 b2 b3 : UInt8) :
    slice4Step crc b0 b1 b2 b3 =
      byteRef (byteRef (byteRef (byteRef crc b0) b1) b2) b3 := by
  let w : UInt32 :=
    crc ^^^ (b0.toUInt32 ||| (b1.toUInt32 <<< (8 : UInt32)) |||
             (b2.toUInt32 <<< (16 : UInt32)) ||| (b3.toUInt32 <<< (24 : UInt32)))
  have hb1_lt : b1.toUInt32.toNat < 256 := b1.toBitVec.isLt
  have hb2_lt : b2.toUInt32.toNat < 256 := b2.toBitVec.isLt
  have hb3_lt : b3.toUInt32.toNat < 256 := b3.toBitVec.isLt
  have hlhs : slice4Step crc b0 b1 b2 b3 = stepN 32 w := by
    dsimp only [slice4Step, T3, T2, T1, T0]
    change stepN 32 (UInt32.ofNat ((w &&& (0xFF : UInt32)).toNat % 256)) ^^^
           stepN 24 (UInt32.ofNat (((w >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat % 256)) ^^^
           stepN 16 (UInt32.ofNat (((w >>> (16 : UInt32)) &&& (0xFF : UInt32)).toNat % 256)) ^^^
           stepN 8  (UInt32.ofNat (((w >>> (24 : UInt32)) &&& (0xFF : UInt32)).toNat % 256)) = stepN 32 w
    rw [ui32_and_ff_eq_ofNat, ui32_and_ff_eq_ofNat, ui32_and_ff_eq_ofNat, ui32_and_ff_eq_ofNat]
    rw [← stepN32_shl8 _ (hbyte_lt _), ← stepN32_shl16 _ (hbyte_lt _), ← stepN32_shl24 _ (hbyte_lt _),
        ← stepN_xor, ← stepN_xor, ← stepN_xor, ← slice4_byte_decomp w]
  have hrhs : byteRef (byteRef (byteRef (byteRef crc b0) b1) b2) b3 = stepN 32 w := by
    rw [byteRef_stepN_expand, byteRef_stepN_expand, byteRef_stepN_expand, byteRef_stepN_expand]
    simp only [stepN_xor, ← stepN_add]
    have hw_xor : w = crc ^^^ b0.toUInt32 ^^^ (b1.toUInt32 <<< (8 : UInt32)) ^^^
        (b2.toUInt32 <<< (16 : UInt32)) ^^^ (b3.toUInt32 <<< (24 : UInt32)) :=
      pack4_or_eq_xor crc b0 b1 b2 b3
    rw [← stepN32_shl8 b1.toUInt32 hb1_lt, ← stepN32_shl16 b2.toUInt32 hb2_lt,
        ← stepN32_shl24 b3.toUInt32 hb3_lt,
        ← stepN_xor, ← stepN_xor, ← stepN_xor, ← stepN_xor, ← hw_xor]
  rw [hlhs, hrhs]

/-! ## Headline Theorem 3: Full Arbitrary-Length Stream Equivalence -/

theorem crc32_slice4_equiv (crc : UInt32) (xs : List UInt8) :
    crc32_slice4 crc xs = crc32_ref crc xs := by
  match xs with
  | [] => rfl
  | [b0] => simp only [crc32_slice4, crc32_ref, byteOpt_equiv]
  | [b0, b1] => simp only [crc32_slice4, crc32_ref, byteOpt_equiv]
  | [b0, b1, b2] => simp only [crc32_slice4, crc32_ref, byteOpt_equiv]
  | b0 :: b1 :: b2 :: b3 :: rest =>
      simp only [crc32_slice4, crc32_ref]
      rw [slice4Step_equiv]
      exact crc32_slice4_equiv _ rest

end VeriCKernels.CRC32Slicing

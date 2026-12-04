/-!
# VeriCKernels.VarintCodec — Universally Verified Unrolled LEB128 / Protobuf Varint32 Codec

Proves universally over ALL `2^32` unsigned integers and ALL arbitrary byte streams `List UInt8`
(zero `sorry`, zero `native_decide`, standard Lean axioms only):
1. `encodeVarint32_opt_equiv`: Unrolled branch-minimized LEB128 encoder equals the recursive spec.
2. `decodeVarint32_opt_equiv`: Unrolled 1-to-5 byte fast-path decoder equals the general loop spec
   on EVERY byte stream (valid, truncated, trailing, or overflowed).
3. `varint32_roundtrip`: Exact streaming bijection
   `∀ (x : UInt32) (rest : List UInt8), decodeVarint32_opt (encodeVarint32_opt x ++ rest) = some (x, rest)`.
-/

namespace VeriCKernels.VarintCodec

/-! ## Reference Recursive Specifications -/

/-- Reference recursive LEB128 32-bit unsigned encoder. -/
def encodeVarint32_ref (x : UInt32) : List UInt8 :=
  if x < 128 then [x.toUInt8]
  else ((x &&& 0x7F) ||| 0x80).toUInt8 :: encodeVarint32_ref (x >>> 7)
termination_by x.toNat
decreasing_by
  have hge : 128 ≤ x.toNat := by
    have hnot : ¬ (x.toNat < 128) := by
      intro hlt; exact ‹¬ (x < 128)› (UInt32.lt_iff_toNat_lt.mpr hlt)
    omega
  rw [UInt32.toNat_shiftRight]
  have h7 : (7 : UInt32).toNat % 32 = 7 := rfl
  rw [h7, Nat.shiftRight_eq_div_pow]
  omega

/-- Reference loop-based LEB128 32-bit decoder (max 5 bytes; rejects non-canonical 5th byte ≥ 16). -/
def decodeVarint32_loop (acc : UInt32) (shift : Nat) : List UInt8 → Option (UInt32 × List UInt8)
  | []      => none
  | b :: bs =>
      let low : UInt32 := (b &&& 0x7F).toUInt32
      if shift = 28 then
        if b < 16 then some (acc ||| (low <<< 28), bs) else none
      else if (b &&& 0x80) == 0 then
        some (acc ||| (low <<< UInt32.ofNat shift), bs)
      else
        decodeVarint32_loop (acc ||| (low <<< UInt32.ofNat shift)) (shift + 7) bs

def decodeVarint32_ref (bs : List UInt8) : Option (UInt32 × List UInt8) :=
  decodeVarint32_loop 0 0 bs

/-! ## Evolved Unrolled Fast-Path Codec (Zero Loop Overhead, 1-to-5 Byte Direct Dispatch) -/

/-- Unrolled 1-to-5 byte encoder (exact match to C99 fast-path encoder). -/
@[inline] def encodeVarint32_opt (x : UInt32) : List UInt8 :=
  if x < 128 then
    [x.toUInt8]
  else if x < 16384 then
    [((x &&& 0x7F) ||| 0x80).toUInt8, (x >>> 7).toUInt8]
  else if x < 2097152 then
    [((x &&& 0x7F) ||| 0x80).toUInt8, (((x >>> 7) &&& 0x7F) ||| 0x80).toUInt8, (x >>> 14).toUInt8]
  else if x < 268435456 then
    [((x &&& 0x7F) ||| 0x80).toUInt8, (((x >>> 7) &&& 0x7F) ||| 0x80).toUInt8,
     (((x >>> 14) &&& 0x7F) ||| 0x80).toUInt8, (x >>> 21).toUInt8]
  else
    [((x &&& 0x7F) ||| 0x80).toUInt8, (((x >>> 7) &&& 0x7F) ||| 0x80).toUInt8,
     (((x >>> 14) &&& 0x7F) ||| 0x80).toUInt8, (((x >>> 21) &&& 0x7F) ||| 0x80).toUInt8,
     (x >>> 28).toUInt8]

/-- Unrolled 1-to-5 byte decoder (exact match to C99 fast-path decoder). -/
@[inline] def decodeVarint32_opt : List UInt8 → Option (UInt32 × List UInt8)
  | [] => none
  | b0 :: r1 =>
      let v0 : UInt32 := (b0 &&& 0x7F).toUInt32
      if (b0 &&& 0x80) == 0 then some (v0, r1)
      else match r1 with
      | [] => none
      | b1 :: r2 =>
          let v1 : UInt32 := v0 ||| ((b1 &&& 0x7F).toUInt32 <<< 7)
          if (b1 &&& 0x80) == 0 then some (v1, r2)
          else match r2 with
          | [] => none
          | b2 :: r3 =>
              let v2 : UInt32 := v1 ||| ((b2 &&& 0x7F).toUInt32 <<< 14)
              if (b2 &&& 0x80) == 0 then some (v2, r3)
              else match r3 with
              | [] => none
              | b3 :: r4 =>
                  let v3 : UInt32 := v2 ||| ((b3 &&& 0x7F).toUInt32 <<< 21)
                  if (b3 &&& 0x80) == 0 then some (v3, r4)
                  else match r4 with
                  | [] => none
                  | b4 :: r5 =>
                      if b4 < 16 then some (v3 ||| ((b4 &&& 0x7F).toUInt32 <<< 28), r5)
                      else none

/-! ## Helper Lemmas -/

private theorem ui32_shr_comp (x : UInt32) (a b : Nat) (hab : a + b < 32) :
    (x >>> UInt32.ofNat a) >>> UInt32.ofNat b = x >>> UInt32.ofNat (a + b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_shiftRight]
  have ha : (UInt32.ofNat a).toNat % 32 = a := by
    have hsz : a < UInt32.size := by show a < 2 ^ 32; omega
    rw [UInt32.toNat_ofNat_of_lt' hsz, Nat.mod_eq_of_lt (by omega)]
  have hb : (UInt32.ofNat b).toNat % 32 = b := by
    have hsz : b < UInt32.size := by show b < 2 ^ 32; omega
    rw [UInt32.toNat_ofNat_of_lt' hsz, Nat.mod_eq_of_lt (by omega)]
  have habm : (UInt32.ofNat (a + b)).toNat % 32 = a + b := by
    have hsz : a + b < UInt32.size := by show a + b < 2 ^ 32; omega
    rw [UInt32.toNat_ofNat_of_lt' hsz, Nat.mod_eq_of_lt (by omega)]
  rw [ha, hb, habm, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem ui32_shr7_lt (x : UInt32) (k : Nat) (h : x.toNat < 128 * k) :
    (x >>> 7).toNat < k := by
  rw [UInt32.toNat_shiftRight]
  have h7 : (7 : UInt32).toNat % 32 = 7 := rfl
  rw [h7, Nat.shiftRight_eq_div_pow]
  omega

private theorem ui32_shr7_ge (x : UInt32) (k : Nat) (h : 128 * k ≤ x.toNat) :
    k ≤ (x >>> 7).toNat := by
  rw [UInt32.toNat_shiftRight]
  have h7 : (7 : UInt32).toNat % 32 = 7 := rfl
  rw [h7, Nat.shiftRight_eq_div_pow]
  omega

private theorem ui32_zero_or (v : UInt32) : (0 : UInt32) ||| (v <<< (0 : UInt32)) = v := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft]
  simp

/-! ## Headline Theorem 1: Unrolled Decoder Equivalence on ALL Byte Streams -/

theorem decodeVarint32_opt_equiv (bs : List UInt8) :
    decodeVarint32_opt bs = decodeVarint32_ref bs := by
  dsimp [decodeVarint32_ref]
  cases bs with
  | nil => rfl
  | cons b0 r1 =>
      simp only [decodeVarint32_opt, decodeVarint32_loop]
      have hz : (0 : UInt32) ||| ((b0 &&& 0x7F).toUInt32 <<< (0 : UInt32)) = (b0 &&& 0x7F).toUInt32 :=
        ui32_zero_or _
      change (if (b0 &&& 0x80) == 0 then some ((b0 &&& 0x7F).toUInt32, r1) else _) =
        (if (b0 &&& 0x80) == 0 then some ((0 : UInt32) ||| ((b0 &&& 0x7F).toUInt32 <<< (0 : UInt32)), r1)
         else decodeVarint32_loop ((0 : UInt32) ||| ((b0 &&& 0x7F).toUInt32 <<< (0 : UInt32))) 7 r1)
      rw [hz]
      split
      · rfl
      · cases r1 with
        | nil => rfl
        | cons b1 r2 =>
            simp only [decodeVarint32_loop]
            split
            · rfl
            · cases r2 with
              | nil => rfl
              | cons b2 r3 =>
                  simp only [decodeVarint32_loop]
                  split
                  · rfl
                  · cases r3 with
                    | nil => rfl
                    | cons b3 r4 =>
                        simp only [decodeVarint32_loop]
                        split
                        · rfl
                        · cases r4 with
                          | nil => rfl
                          | cons b4 r5 =>
                              simp only [decodeVarint32_loop]
                              rfl

/-! ## Headline Theorem 2: Unrolled Encoder Equivalence on ALL `2^32` Inputs -/

theorem encodeVarint32_opt_equiv (x : UInt32) :
    encodeVarint32_opt x = encodeVarint32_ref x := by
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h14 : (x >>> (7 : UInt32)) >>> (7 : UInt32) = x >>> (14 : UInt32) :=
    ui32_shr_comp x 7 7 (by decide)
  have h21 : (x >>> (14 : UInt32)) >>> (7 : UInt32) = x >>> (21 : UInt32) :=
    ui32_shr_comp x 14 7 (by decide)
  have h28 : (x >>> (21 : UInt32)) >>> (7 : UInt32) = x >>> (28 : UInt32) :=
    ui32_shr_comp x 21 7 (by decide)
  have c128 : (128 : UInt32).toNat = 128 := rfl
  have c16k : (16384 : UInt32).toNat = 16384 := rfl
  have c2m  : (2097152 : UInt32).toNat = 2097152 := rfl
  have c268m : (268435456 : UInt32).toNat = 268435456 := rfl
  unfold encodeVarint32_opt
  by_cases h1 : x < 128
  · rw [ite_eq_left h1]; unfold encodeVarint32_ref; rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    have h1n : 128 ≤ x.toNat := by
      have := mt UInt32.lt_iff_toNat_lt.mpr h1; omega
    by_cases h2 : x < 16384
    · rw [ite_eq_left h2]
      have h2lt : (x >>> 7) < 128 := UInt32.lt_iff_toNat_lt.mpr (ui32_shr7_lt x 128 (by
        have := UInt32.lt_iff_toNat_lt.mp h2; omega))
      rw [encodeVarint32_ref, ite_eq_right h1]
      rw [encodeVarint32_ref, ite_eq_left h2lt]
    · rw [ite_eq_right h2]
      have h2n : 16384 ≤ x.toNat := by
        have := mt UInt32.lt_iff_toNat_lt.mpr h2; omega
      have h2ge : ¬ ((x >>> 7) < 128) := by
        intro hc; have := UInt32.lt_iff_toNat_lt.mp hc; have := ui32_shr7_ge x 128 (by omega); omega
      by_cases h3 : x < 2097152
      · rw [ite_eq_left h3]
        have h3lt : (x >>> 14) < 128 := by
          rw [← h14]; apply UInt32.lt_iff_toNat_lt.mpr
          apply ui32_shr7_lt _ 128
          have := UInt32.lt_iff_toNat_lt.mp h3
          have := ui32_shr7_lt x 16384 (by omega); omega
        rw [encodeVarint32_ref, ite_eq_right h1]
        rw [encodeVarint32_ref, ite_eq_right h2ge, h14]
        rw [encodeVarint32_ref, ite_eq_left h3lt]
      · rw [ite_eq_right h3]
        have h3n : 2097152 ≤ x.toNat := by
          have := mt UInt32.lt_iff_toNat_lt.mpr h3; omega
        have h3ge : ¬ ((x >>> 14) < 128) := by
          rw [← h14]; intro hc; have := UInt32.lt_iff_toNat_lt.mp hc
          have g1 := ui32_shr7_ge x 16384 (by omega)
          have g2 := ui32_shr7_ge (x >>> 7) 128 (by omega); omega
        by_cases h4 : x < 268435456
        · rw [ite_eq_left h4]
          have h4lt : (x >>> 21) < 128 := by
            rw [← h21, ← h14]; apply UInt32.lt_iff_toNat_lt.mpr
            have := UInt32.lt_iff_toNat_lt.mp h4
            have g1 := ui32_shr7_lt x 2097152 (by omega)
            have g2 := ui32_shr7_lt (x >>> 7) 16384 (by omega)
            exact ui32_shr7_lt _ 128 (by omega)
          rw [encodeVarint32_ref, ite_eq_right h1]
          rw [encodeVarint32_ref, ite_eq_right h2ge, h14]
          rw [encodeVarint32_ref, ite_eq_right h3ge, h21]
          rw [encodeVarint32_ref, ite_eq_left h4lt]
        · rw [ite_eq_right h4]
          have h4n : 268435456 ≤ x.toNat := by
            have := mt UInt32.lt_iff_toNat_lt.mpr h4; omega
          have h4ge : ¬ ((x >>> 21) < 128) := by
            rw [← h21, ← h14]; intro hc; have := UInt32.lt_iff_toNat_lt.mp hc
            have g1 := ui32_shr7_ge x 2097152 (by omega)
            have g2 := ui32_shr7_ge (x >>> 7) 16384 (by omega)
            have g3 := ui32_shr7_ge ((x >>> 7) >>> 7) 128 (by omega); omega
          have h5lt : (x >>> 28) < 128 := by
            apply UInt32.lt_iff_toNat_lt.mpr
            rw [UInt32.toNat_shiftRight]
            have h28m : (28 : UInt32).toNat % 32 = 28 := rfl
            rw [h28m, Nat.shiftRight_eq_div_pow]; omega
          rw [encodeVarint32_ref, ite_eq_right h1]
          rw [encodeVarint32_ref, ite_eq_right h2ge, h14]
          rw [encodeVarint32_ref, ite_eq_right h3ge, h21]
          rw [encodeVarint32_ref, ite_eq_right h4ge, h28]
          rw [encodeVarint32_ref, ite_eq_left h5lt]

/-! ## Headline Theorem 3: Exact Streaming Round-Trip Bijection (ALL `2^32` Inputs + Arbitrary Suffix) -/

private theorem low7_or80_msb_set (u : UInt32) :
    ((((u &&& 0x7F) ||| 0x80).toUInt8) &&& (0x80 : UInt8) == (0 : UInt8)) = false := by
  have h1 : (((u &&& 0x7F) ||| 0x80).toUInt8 &&& (0x80 : UInt8)).toNat = 128 := by
    rw [UInt8.toNat_and, UInt32.toNat_toUInt8, UInt32.toNat_or, UInt32.toNat_and]
    have hlt : (u.toNat &&& 0x7F) < 128 := by
      have : u.toNat &&& 0x7F ≤ 0x7F := Nat.and_le_right; omega
    have hor : ((u.toNat &&& 0x7F) ||| 0x80) = (u.toNat &&& 0x7F) + 128 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      have h7f : (u.toNat &&& 0x7F).testBit i = (decide (i < 7) && u.toNat.testBit i) := by
        rw [Nat.testBit_and]
        have h : (0x7F : Nat).testBit i = decide (i < 7) := by
          by_cases hi : i < 7
          · match i, hi with
            | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
            | 4, _ => decide | 5, _ => decide | 6, _ => decide
          · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have : 128 ≤ 2 ^ i := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)
              simpa using this
            rw [Nat.div_eq_of_lt (by omega)]; simp [hi]
        rw [h, Bool.and_comm]
      have hsum := Nat.testBit_two_pow_mul_add (a := 1) (b := u.toNat &&& 0x7F) (i := 7) (j := i) hlt
      have h128 : 2 ^ 7 * 1 + (u.toNat &&& 0x7F) = (u.toNat &&& 0x7F) + 128 := by omega
      rw [h128] at hsum; rw [hsum]
      by_cases hi : i < 7
      · have h80 : (0x80 : Nat).testBit i = false := by
          match i, hi with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
          | 4, _ => decide | 5, _ => decide | 6, _ => decide
        simp [hi, h80]
      · by_cases hi7 : i = 7
        · subst hi7; simp [h7f]; decide
        · have hgt : 8 ≤ i := by omega
          have h80 : (0x80 : Nat).testBit i = false := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have : 256 ≤ 2 ^ i := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
              simpa using this
            rw [Nat.div_eq_of_lt (by omega)]
          have hsub : 1 ≤ i - 7 := by omega
          have h1b : (1 : Nat).testBit (i - 7) = false := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have : 2 ≤ 2 ^ (i - 7) := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) hsub
              simpa using this
            rw [Nat.div_eq_of_lt (by omega)]
          simp [hi, h7f, h80, h1b]
    change (((u.toNat &&& 0x7F) ||| 0x80) % 256) &&& 128 = 128
    rw [hor, Nat.mod_eq_of_lt (by omega)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    have hsum := Nat.testBit_two_pow_mul_add (a := 1) (b := u.toNat &&& 0x7F) (i := 7) (j := i) hlt
    have h128 : 2 ^ 7 * 1 + (u.toNat &&& 0x7F) = (u.toNat &&& 0x7F) + 128 := by omega
    rw [h128] at hsum; rw [hsum]
    by_cases hi : i < 7
    · have h80 : (128 : Nat).testBit i = false := by
        match i, hi with
        | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
        | 4, _ => decide | 5, _ => decide | 6, _ => decide
      simp [h80]
    · by_cases hi7 : i = 7
      · subst hi7; simp
      · have hgt : 8 ≤ i := by omega
        have h80 : (128 : Nat).testBit i = false := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 256 ≤ 2 ^ i := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
            simpa using this
          rw [Nat.div_eq_of_lt (by omega)]
        simp [h80]
  cases h : ((((u &&& 0x7F) ||| 0x80).toUInt8) &&& (0x80 : UInt8) == (0 : UInt8))
  · rfl
  · have heq := beq_iff_eq.mp h
    rw [heq] at h1; simp at h1

private theorem low7_or80_mask7f (u : UInt32) :
    ((((u &&& 0x7F) ||| 0x80).toUInt8) &&& (0x7F : UInt8)).toUInt32 = u &&& 0x7F := by
  apply UInt32.toNat_inj.mp
  rw [UInt8.toNat_toUInt32, UInt8.toNat_and, UInt32.toNat_toUInt8, UInt32.toNat_or, UInt32.toNat_and]
  apply Nat.eq_of_testBit_eq; intro i
  change (((((u.toNat &&& 0x7F) ||| 0x80) % 256) &&& 0x7F).testBit i) = (u.toNat &&& 0x7F).testBit i
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  rw [Nat.testBit_and, h256, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_and]
  by_cases hi : i < 7
  · have h80 : (0x80 : Nat).testBit i = false := by
      match i, hi with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
      | 4, _ => decide | 5, _ => decide | 6, _ => decide
    have h7f : (0x7F : Nat).testBit i = true := by
      match i, hi with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
      | 4, _ => decide | 5, _ => decide | 6, _ => decide
    have hi8 : i < 8 := by omega
    simp [hi8, h80, h7f]
  · have h7f : (0x7F : Nat).testBit i = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 128 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)
        simpa using this
      rw [Nat.div_eq_of_lt (by omega)]
    simp [h7f]

private theorem lt128_msb_zero (u : UInt32) (hu : u.toNat < 128) :
    (u.toUInt8 &&& (0x80 : UInt8) == (0 : UInt8)) = true := by
  apply beq_iff_eq.mpr
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and, UInt32.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
  change u.toNat &&& 128 = 0
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 7
  · have h80 : (128 : Nat).testBit i = false := by
      match i, hi with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
      | 4, _ => decide | 5, _ => decide | 6, _ => decide
    simp [h80]
  · have hu0 : u.toNat.testBit i = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 128 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)
        simpa using this
      rw [Nat.div_eq_of_lt (by omega)]
    simp [hu0]

private theorem lt128_mask7f (u : UInt32) (hu : u.toNat < 128) :
    (u.toUInt8 &&& (0x7F : UInt8)).toUInt32 = u := by
  apply UInt32.toNat_inj.mp
  rw [UInt8.toNat_toUInt32, UInt8.toNat_and, UInt32.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
  change u.toNat &&& 0x7F = u.toNat
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 7
  · have h7f : (0x7F : Nat).testBit i = true := by
      match i, hi with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
      | 4, _ => decide | 5, _ => decide | 6, _ => decide
    simp [h7f]
  · have hu0 : u.toNat.testBit i = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 128 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)
        simpa using this
      rw [Nat.div_eq_of_lt (by omega)]
    simp [hu0]

private theorem reassemble_step (x : UInt32) (k : Nat) (hk : k + 7 ≤ 32) :
    (x &&& (UInt32.ofNat (2 ^ k - 1))) ||| (((x >>> UInt32.ofNat k) &&& 0x7F) <<< UInt32.ofNat k) =
      x &&& (UInt32.ofNat (2 ^ (k + 7) - 1)) := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq; intro i
  have hmask : ∀ (m : Nat), m ≤ 32 → ∀ j, j < 32 →
      (UInt32.ofNat (2 ^ m - 1)).toNat.testBit j = decide (j < m) := by
    intro m hm j hj
    have hlt : 2 ^ m - 1 < 2 ^ 32 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      have hpos := Nat.two_pow_pos m
      omega
    have hsz : 2 ^ m - 1 < UInt32.size := hlt
    rw [UInt32.toNat_ofNat_of_lt' hsz, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 32
  · rw [UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_shiftLeft,
        UInt32.toNat_and, UInt32.toNat_shiftRight]
    have hkm : (UInt32.ofNat k).toNat % 32 = k := by
      have hsz : k < UInt32.size := by show k < 2 ^ 32; omega
      rw [UInt32.toNat_ofNat_of_lt' hsz, Nat.mod_eq_of_lt (by omega)]
    rw [hkm, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
        Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and]
    rw [hmask k (by omega) i hi, hmask (k + 7) hk i hi]
    by_cases h1 : i < k
    · have h2 : ¬ (k ≤ i) := by omega
      have h3 : i < k + 7 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i < k + 7
      · have hk_le : k ≤ i := by omega
        have hsub : k + (i - k) = i := by omega
        have h7f : Nat.testBit 127 (i - k) = true := by
          have hlt7 : i - k < 7 := by omega
          have h7all : ∀ j : Fin 7, Nat.testBit 127 j.1 = true := by decide
          exact h7all ⟨i - k, hlt7⟩
        simp [h1, h2, hk_le, hsub, h7f]
      · have hk_le : k ≤ i := by omega
        have h7f : Nat.testBit 127 (i - k) = false := by
          have : 7 ≤ i - k := by omega
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 128 ≤ 2 ^ (i - k) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) this
            simpa using this
          rw [Nat.div_eq_of_lt (by omega)]
        simp [h1, h2, hk_le, h7f]
  · have hge : 32 ≤ i := by omega
    have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    have hlt1 : ((x &&& UInt32.ofNat (2 ^ k - 1)) ||| (((x >>> UInt32.ofNat k) &&& 0x7F) <<< UInt32.ofNat k)).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt32.toBitVec _ |>.isLt) hpow
    have hlt2 : (x &&& UInt32.ofNat (2 ^ (k + 7) - 1)).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt32.toBitVec _ |>.isLt) hpow
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

private theorem reassemble_top (x : UInt32) (k : Nat) (hk : k < 32) :
    (x &&& UInt32.ofNat (2 ^ k - 1)) ||| ((x >>> UInt32.ofNat k) <<< UInt32.ofNat k) = x := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 32
  · rw [UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight]
    have hkm : (UInt32.ofNat k).toNat % 32 = k := by
      have hsz : k < UInt32.size := by show k < 2 ^ 32; omega
      rw [UInt32.toNat_ofNat_of_lt' hsz, Nat.mod_eq_of_lt hk]
    have hmask : (UInt32.ofNat (2 ^ k - 1)).toNat.testBit i = decide (i < k) := by
      have hsz : 2 ^ k - 1 < UInt32.size := by
        show 2 ^ k - 1 < 2 ^ 32
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 32)
        have hpos := Nat.two_pow_pos k; omega
      rw [UInt32.toNat_ofNat_of_lt' hsz, Nat.testBit_two_pow_sub_one]
    rw [hkm, Nat.testBit_or, Nat.testBit_and, hmask, Nat.testBit_mod_two_pow, decide_eq_true hi,
        Bool.true_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h1 : i < k
    · have h2 : ¬ (k ≤ i) := by omega
      simp [h1, h2]
    · have h2 : k ≤ i := by omega
      have hsub : k + (i - k) = i := by omega
      simp [h1, h2, hsub]
  · have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt1 : ((x &&& UInt32.ofNat (2 ^ k - 1)) ||| ((x >>> UInt32.ofNat k) <<< UInt32.ofNat k)).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt32.toBitVec _ |>.isLt) hpow
    have hlt2 : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.toBitVec.isLt hpow
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

theorem varint32_roundtrip (x : UInt32) (rest : List UInt8) :
    decodeVarint32_opt (encodeVarint32_opt x ++ rest) = some (x, rest) := by
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have c128 : (128 : UInt32).toNat = 128 := rfl
  have c16k : (16384 : UInt32).toNat = 16384 := rfl
  have c2m  : (2097152 : UInt32).toNat = 2097152 := rfl
  have c268m : (268435456 : UInt32).toNat = 268435456 := rfl
  unfold encodeVarint32_opt
  by_cases h1 : x < 128
  · rw [ite_eq_left h1]
    have hx1 : x.toNat < 128 := UInt32.lt_iff_toNat_lt.mp h1
    simp only [List.cons_append, List.nil_append, decodeVarint32_opt, lt128_msb_zero x hx1,
      ↓reduceIte, lt128_mask7f x hx1]
  · rw [ite_eq_right h1]
    by_cases h2 : x < 16384
    · rw [ite_eq_left h2]
      have hx2 : (x >>> 7).toNat < 128 := ui32_shr7_lt x 128 (by
        have := UInt32.lt_iff_toNat_lt.mp h2; omega)
      simp only [List.cons_append, List.nil_append, decodeVarint32_opt,
        low7_or80_msb_set, low7_or80_mask7f, lt128_msb_zero _ hx2, lt128_mask7f _ hx2,
        Bool.false_eq_true, ↓reduceIte]
      have hre := reassemble_top x 7 (by decide)
      have h7 : UInt32.ofNat (2 ^ 7 - 1) = (0x7F : UInt32) := by decide
      rw [h7] at hre
      exact congrArg (fun v => some (v, rest)) hre
    · rw [ite_eq_right h2]
      by_cases h3 : x < 2097152
      · rw [ite_eq_left h3]
        have hx3 : (x >>> 14).toNat < 128 := by
          rw [UInt32.toNat_shiftRight]
          have h14m : (14 : UInt32).toNat % 32 = 14 := rfl
          have := UInt32.lt_iff_toNat_lt.mp h3
          rw [h14m, Nat.shiftRight_eq_div_pow]; omega
        simp only [List.cons_append, List.nil_append, decodeVarint32_opt,
          low7_or80_msb_set, low7_or80_mask7f, lt128_msb_zero _ hx3, lt128_mask7f _ hx3,
          Bool.false_eq_true, ↓reduceIte]
        have hs1 := reassemble_step x 7 (by decide)
        have hre := reassemble_top x 14 (by decide)
        have h7 : UInt32.ofNat (2 ^ 7 - 1) = (0x7F : UInt32) := by decide
        have hk7 : UInt32.ofNat 7 = (7 : UInt32) := rfl
        have hk14 : UInt32.ofNat 14 = (14 : UInt32) := rfl
        rw [h7, hk7] at hs1
        rw [hk14] at hre
        have hcomb : (x &&& (0x7F : UInt32)) ||| (((x >>> (7 : UInt32)) &&& (0x7F : UInt32)) <<< (7 : UInt32)) |||
            ((x >>> (14 : UInt32)) <<< (14 : UInt32)) = x := by
          rw [hs1]; exact hre
        exact congrArg (fun v => some (v, rest)) hcomb
      · rw [ite_eq_right h3]
        by_cases h4 : x < 268435456
        · rw [ite_eq_left h4]
          have hx4 : (x >>> 21).toNat < 128 := by
            rw [UInt32.toNat_shiftRight]
            have h21m : (21 : UInt32).toNat % 32 = 21 := rfl
            have := UInt32.lt_iff_toNat_lt.mp h4
            rw [h21m, Nat.shiftRight_eq_div_pow]; omega
          simp only [List.cons_append, List.nil_append, decodeVarint32_opt,
            low7_or80_msb_set, low7_or80_mask7f, lt128_msb_zero _ hx4, lt128_mask7f _ hx4,
            Bool.false_eq_true, ↓reduceIte]
          have hs1 := reassemble_step x 7 (by decide)
          have hs2 := reassemble_step x 14 (by decide)
          have hre := reassemble_top x 21 (by decide)
          have h7 : UInt32.ofNat (2 ^ 7 - 1) = (0x7F : UInt32) := by decide
          have hk7 : UInt32.ofNat 7 = (7 : UInt32) := rfl
          have hk14 : UInt32.ofNat 14 = (14 : UInt32) := rfl
          have hk21 : UInt32.ofNat 21 = (21 : UInt32) := rfl
          rw [h7, hk7] at hs1
          rw [hk14] at hs2
          rw [hk21] at hre
          have hcomb : (x &&& (0x7F : UInt32)) ||| (((x >>> (7 : UInt32)) &&& (0x7F : UInt32)) <<< (7 : UInt32)) |||
              (((x >>> (14 : UInt32)) &&& (0x7F : UInt32)) <<< (14 : UInt32)) |||
              ((x >>> (21 : UInt32)) <<< (21 : UInt32)) = x := by
            rw [hs1, hs2]; exact hre
          exact congrArg (fun v => some (v, rest)) hcomb
        · rw [ite_eq_right h4]
          have hx5 : (x >>> 28).toNat < 16 := by
            rw [UInt32.toNat_shiftRight]
            have h28m : (28 : UInt32).toNat % 32 = 28 := rfl
            rw [h28m, Nat.shiftRight_eq_div_pow]; omega
          have hx5_u8 : (x >>> 28).toUInt8 < 16 := by
            apply UInt8.lt_iff_toNat_lt.mpr
            rw [UInt32.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]; exact hx5
          have hx5_128 : (x >>> 28).toNat < 128 := by omega
          simp only [List.cons_append, List.nil_append, decodeVarint32_opt,
            low7_or80_msb_set, low7_or80_mask7f, hx5_u8, lt128_mask7f _ hx5_128,
            Bool.false_eq_true, ↓reduceIte]
          have hs1 := reassemble_step x 7 (by decide)
          have hs2 := reassemble_step x 14 (by decide)
          have hs3 := reassemble_step x 21 (by decide)
          have hre := reassemble_top x 28 (by decide)
          have h7 : UInt32.ofNat (2 ^ 7 - 1) = (0x7F : UInt32) := by decide
          have hk7 : UInt32.ofNat 7 = (7 : UInt32) := rfl
          have hk14 : UInt32.ofNat 14 = (14 : UInt32) := rfl
          have hk21 : UInt32.ofNat 21 = (21 : UInt32) := rfl
          have hk28 : UInt32.ofNat 28 = (28 : UInt32) := rfl
          rw [h7, hk7] at hs1
          rw [hk14] at hs2
          rw [hk21] at hs3
          rw [hk28] at hre
          have hcomb : (x &&& (0x7F : UInt32)) ||| (((x >>> (7 : UInt32)) &&& (0x7F : UInt32)) <<< (7 : UInt32)) |||
              (((x >>> (14 : UInt32)) &&& (0x7F : UInt32)) <<< (14 : UInt32)) |||
              (((x >>> (21 : UInt32)) &&& (0x7F : UInt32)) <<< (21 : UInt32)) |||
              ((x >>> (28 : UInt32)) <<< (28 : UInt32)) = x := by
            rw [hs1, hs2, hs3]; exact hre
          exact congrArg (fun v => some (v, rest)) hcomb

end VeriCKernels.VarintCodec

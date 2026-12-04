import VeriCKernels.VeriC

/-!
# VeriCKernels.PopcountSWAR — Universally Verified Branchless 64-bit SWAR Popcount

Proves universally over ALL `2^64` inputs (`∀ x : UInt64`, zero `sorry`, zero `native_decide`,
zero `bv_decide` / `Lean.ofReduceBool`, standard Lean axioms only) that the branchless SWAR
(SIMD Within A Register) `VeriC.Expr64` kernel equals the 64-step bit-counting specification.
-/

namespace VeriCKernels.PopcountSWAR

open VeriCKernels.VeriC

/-- Reference 64-bit population count specification (64-step bit-counting loop). -/
def bitCountNat : Nat → Nat → Nat
  | 0, _     => 0
  | k + 1, n => (n % 2) + bitCountNat k (n / 2)

def popcount64_ref (x : UInt64) : UInt64 :=
  UInt64.ofNat (bitCountNat 64 x.toNat)

/-- Evolved branchless SWAR popcount expressed directly in `VeriC.Expr64`. -/
def popcount64_swar_ir : Expr64 :=
  .letB (.sub (.var 0) (.band (.shr (.var 0) 1) (.const 0x5555555555555555)))
    (.letB (.add (.band (.var 0) (.const 0x3333333333333333))
                 (.band (.shr (.var 0) 2) (.const 0x3333333333333333)))
      (.letB (.band (.add (.var 0) (.shr (.var 0) 4)) (.const 0x0f0f0f0f0f0f0f0f))
        (.shr (.mul (.var 0) (.const 0x0101010101010101)) 56)))

/-- Executable Lean wrapper matching `popcount64_swar_ir` for direct runtime benchmarking. -/
@[inline] def popcount64_swar_opt (x : UInt64) : UInt64 :=
  let t1 : UInt64 := x - ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))
  let t2 : UInt64 := (t1 &&& (0x3333333333333333 : UInt64)) +
                     ((t1 >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))
  let t3 : UInt64 := (t2 + (t2 >>> (4 : UInt64))) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  (t3 * (0x0101010101010101 : UInt64)) >>> (56 : UInt64)

/-! ## Bitwise Arithmetic Helpers on `Nat` -/

private theorem land_split (w : Nat) (a b : Nat) :
    a &&& b = ((a % 2 ^ w) &&& (b % 2 ^ w)) + 2 ^ w * ((a / 2 ^ w) &&& (b / 2 ^ w)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hlt : (a % 2 ^ w) &&& (b % 2 ^ w) < 2 ^ w := by
    have ha : a % 2 ^ w < 2 ^ w := Nat.mod_lt a (Nat.two_pow_pos w)
    exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  rw [Nat.add_comm ((a % 2 ^ w) &&& (b % 2 ^ w)), Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hi : i < w
  · simp [hi, Nat.testBit_and, Nat.testBit_mod_two_pow]
  · simp [hi, Nat.testBit_and, Nat.testBit_div_two_pow]
    have : i - w + w = i := by omega
    rw [this]

private theorem bitCountNat_add (a b n : Nat) :
    bitCountNat (a + b) n = bitCountNat a n + bitCountNat b (n / 2 ^ a) := by
  induction a generalizing n with
  | zero => simp [bitCountNat]
  | succ a ih =>
      rw [Nat.succ_add, bitCountNat, bitCountNat, ih (n / 2)]
      have hdiv : n / 2 / 2 ^ a = n / 2 ^ (a + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hdiv, Nat.add_assoc]

private theorem bitCountNat_le (k n : Nat) : bitCountNat k n ≤ k := by
  induction k generalizing n with
  | zero => simp [bitCountNat]
  | succ k ih =>
      simp only [bitCountNat]
      have h1 : n % 2 ≤ 1 := by omega
      have h2 := ih (n / 2)
      omega

/-! ## Stage 1: 2-bit Lane Packing (`x - ((x >>> 1) &&& 0x5555...)`) -/

private def mask2 : Nat → Nat
  | 0 => 0
  | k + 1 => 1 + 4 * mask2 k

private def pack2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => bitCountNat 2 n + 4 * pack2 k (n / 4)

private theorem land_one_eq_mod_two (m : Nat) : m &&& 1 = m % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i' =>
      have h1 : (1 : Nat).testBit (i' + 1) = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 2 ≤ 2 ^ (i' + 1) := by
          have := Nat.two_pow_pos i'
          rw [Nat.pow_succ]; omega
        rw [Nat.div_eq_of_lt (by omega)]
      have h2 : (m % 2).testBit (i' + 1) = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 2 ≤ 2 ^ (i' + 1) := by
          have := Nat.two_pow_pos i'
          rw [Nat.pow_succ]; omega
        have hm : m % 2 < 2 := Nat.mod_lt m (by decide)
        rw [Nat.div_eq_of_lt (by omega)]
      simp [h2]

private theorem step1_nat (k n : Nat) (hn : n < 4 ^ k) :
    n ≥ (n / 2) &&& mask2 k ∧ n - ((n / 2) &&& mask2 k) = pack2 k n := by
  induction k generalizing n with
  | zero =>
      have : n = 0 := by simpa using hn
      subst this; simp [mask2, pack2]
  | succ k ih =>
      have hdiv : n / 4 < 4 ^ k := by
        rw [Nat.pow_succ] at hn; omega
      have hsplit := land_split 2 (n / 2) (mask2 (k + 1))
      have hm_mod : mask2 (k + 1) % 4 = 1 := by
        show (1 + 4 * mask2 k) % 4 = 1; omega
      have hm_div : mask2 (k + 1) / 4 = mask2 k := by
        show (1 + 4 * mask2 k) / 4 = mask2 k; omega
      have hndiv : (n / 2) / 4 = (n / 4) / 2 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      have hlow : ((n / 2) % 4) &&& 1 = (n / 2) % 2 := by
        rw [land_one_eq_mod_two]; omega
      have hland : (n / 2) &&& mask2 (k + 1) = (n / 2) % 2 + 4 * ((n / 4 / 2) &&& mask2 k) := by
        have h4 : (2 : Nat) ^ 2 = 4 := rfl
        rw [h4, hm_mod, hm_div, hndiv, hlow] at hsplit
        exact hsplit
      have ⟨hge, heq⟩ := ih (n / 4) hdiv
      have hbc2 : bitCountNat 2 n = n % 2 + (n / 2) % 2 := by simp [bitCountNat]
      have hge_full : n ≥ (n / 2) &&& mask2 (k + 1) := by rw [hland]; omega
      refine ⟨hge_full, ?_⟩
      rw [hland, pack2, hbc2]
      omega

/-! ## Stage 2: 4-bit Lane Packing (`(t1 &&& 0x3333...) + ((t1 >>> 2) &&& 0x3333...)`) -/

private def mask4 : Nat → Nat
  | 0 => 0
  | k + 1 => 3 + 16 * mask4 k

private def pack4 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => bitCountNat 4 n + 16 * pack4 k (n / 16)

private theorem pack2_two_step (k n : Nat) :
    pack2 (2 * (k + 1)) n =
      bitCountNat 2 n + 4 * bitCountNat 2 (n / 4) + 16 * pack2 (2 * k) (n / 16) := by
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h2, pack2, pack2]
  have hd : n / 4 / 4 = n / 16 := by rw [Nat.div_div_eq_div_mul]
  rw [hd]; omega

private theorem land_three_of_le_two (a : Nat) (ha : a ≤ 2) : a &&& 3 = a := by
  match a, ha with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide

private theorem step2_nat (k n : Nat) :
    (pack2 (2 * k) n &&& mask4 k) + ((pack2 (2 * k) n / 4) &&& mask4 k) = pack4 k n := by
  induction k generalizing n with
  | zero => simp [pack2, mask4, pack4]
  | succ k ih =>
      rw [pack2_two_step, pack4]
      let a := bitCountNat 2 n
      let b := bitCountNat 2 (n / 4)
      let rest := pack2 (2 * k) (n / 16)
      have ha : a ≤ 2 := bitCountNat_le 2 n
      have hb : b ≤ 2 := bitCountNat_le 2 (n / 4)
      have hm_mod : mask4 (k + 1) % 16 = 3 := by
        show (3 + 16 * mask4 k) % 16 = 3; omega
      have hm_div : mask4 (k + 1) / 16 = mask4 k := by
        show (3 + 16 * mask4 k) / 16 = mask4 k; omega
      have hlow1 : (a + 4 * b) &&& 3 = a := by
        have hsp := land_split 2 (a + 4 * b) 3
        have h4 : (2 : Nat) ^ 2 = 4 := rfl
        have hamod : (a + 4 * b) % 4 = a := by omega
        have h3m : (3 : Nat) % 4 = 3 := rfl
        have h3d : (3 : Nat) / 4 = 0 := rfl
        rw [h4, h3m, h3d, hamod, land_three_of_le_two a ha] at hsp
        simpa using hsp
      have ht1 : (a + 4 * b + 16 * rest) &&& mask4 (k + 1) = a + 16 * (rest &&& mask4 k) := by
        have hsp := land_split 4 (a + 4 * b + 16 * rest) (mask4 (k + 1))
        have h16 : (2 : Nat) ^ 4 = 16 := rfl
        have hmod1 : (a + 4 * b + 16 * rest) % 16 = a + 4 * b := by omega
        have hdiv1 : (a + 4 * b + 16 * rest) / 16 = rest := by omega
        rw [h16, hm_mod, hm_div, hmod1, hdiv1, hlow1] at hsp
        exact hsp
      have hdiv4 : (a + 4 * b + 16 * rest) / 4 = b + 4 * rest := by omega
      have hlow2 : (b + 4 * (rest % 4)) &&& 3 = b := by
        have hsp := land_split 2 (b + 4 * (rest % 4)) 3
        have h4 : (2 : Nat) ^ 2 = 4 := rfl
        have hbmod : (b + 4 * (rest % 4)) % 4 = b := by omega
        have h3m : (3 : Nat) % 4 = 3 := rfl
        have h3d : (3 : Nat) / 4 = 0 := rfl
        rw [h4, h3m, h3d, hbmod, land_three_of_le_two b hb] at hsp
        simpa using hsp
      have ht2 : (b + 4 * rest) &&& mask4 (k + 1) = b + 16 * ((rest / 4) &&& mask4 k) := by
        have hsp := land_split 4 (b + 4 * rest) (mask4 (k + 1))
        have h16 : (2 : Nat) ^ 4 = 16 := rfl
        have hmod2 : (b + 4 * rest) % 16 = b + 4 * (rest % 4) := by omega
        have hdiv2 : (b + 4 * rest) / 16 = rest / 4 := by omega
        rw [h16, hm_mod, hm_div, hmod2, hdiv2, hlow2] at hsp
        exact hsp
      change ((a + 4 * b + 16 * rest) &&& mask4 (k + 1)) +
             (((a + 4 * b + 16 * rest) / 4) &&& mask4 (k + 1)) = bitCountNat 4 n + 16 * pack4 k (n / 16)
      rw [ht1, hdiv4, ht2]
      have hbc4 : bitCountNat 4 n = a + b := by
        have := bitCountNat_add 2 2 n
        simpa [a, b] using this
      have hih : (rest &&& mask4 k) + ((rest / 4) &&& mask4 k) = pack4 k (n / 16) := ih (n / 16)
      rw [hbc4]
      omega

/-! ## Stage 3: 8-bit Lane Packing (`(t2 + (t2 >>> 4)) &&& 0x0f0f...`) -/

private def mask8 : Nat → Nat
  | 0 => 0
  | k + 1 => 15 + 256 * mask8 k

private def pack8 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => bitCountNat 8 n + 256 * pack8 k (n / 256)

private theorem pack4_two_step (k n : Nat) :
    pack4 (2 * (k + 1)) n =
      bitCountNat 4 n + 16 * bitCountNat 4 (n / 16) + 256 * pack4 (2 * k) (n / 256) := by
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h2, pack4, pack4]
  have hd : n / 16 / 16 = n / 256 := by rw [Nat.div_div_eq_div_mul]
  rw [hd]; omega

private theorem land_fifteen_of_le_eight (x : Nat) (hx : x ≤ 8) : x &&& 15 = x := by
  match x, hx with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide | 8, _ => decide

private theorem step3_nat (k n : Nat) :
    (pack4 (2 * k) n + pack4 (2 * k) n / 16) &&& mask8 k = pack8 k n := by
  induction k generalizing n with
  | zero => simp [pack4, mask8, pack8]
  | succ k ih =>
      rw [pack4_two_step, pack8]
      let a := bitCountNat 4 n
      let b := bitCountNat 4 (n / 16)
      let rest := pack4 (2 * k) (n / 256)
      have ha : a ≤ 4 := bitCountNat_le 4 n
      have hb : b ≤ 4 := bitCountNat_le 4 (n / 16)
      have hrest_mod_le : rest % 16 ≤ 4 := by
        cases k with
        | zero => simp [rest, pack4]
        | succ k' =>
            have h2k : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
            have hmod : rest % 16 = bitCountNat 4 (n / 256) := by
              dsimp only [rest]; rw [h2k, pack4]
              have hle := bitCountNat_le 4 (n / 256)
              omega
            rw [hmod]
            exact bitCountNat_le 4 (n / 256)
      have hdiv16 : (a + 16 * b + 256 * rest) / 16 = b + 16 * rest := by omega
      have hsum : a + 16 * b + 256 * rest + (b + 16 * rest) =
          (a + b) + 16 * (b + rest % 16) + 256 * (rest + rest / 16) := by omega
      have hm_mod : mask8 (k + 1) % 256 = 15 := by
        show (15 + 256 * mask8 k) % 256 = 15; omega
      have hm_div : mask8 (k + 1) / 256 = mask8 k := by
        show (15 + 256 * mask8 k) / 256 = mask8 k; omega
      have hlow15 : ((a + b) + 16 * (b + rest % 16)) &&& 15 = a + b := by
        have hsp := land_split 4 ((a + b) + 16 * (b + rest % 16)) 15
        have h16 : (2 : Nat) ^ 4 = 16 := rfl
        have h15m : (15 : Nat) % 16 = 15 := rfl
        have h15d : (15 : Nat) / 16 = 0 := rfl
        have habm : ((a + b) + 16 * (b + rest % 16)) % 16 = a + b := by omega
        rw [h16, h15m, h15d, habm, land_fifteen_of_le_eight (a + b) (by omega)] at hsp
        simpa using hsp
      have hstep : ((a + b) + 16 * (b + rest % 16) + 256 * (rest + rest / 16)) &&& mask8 (k + 1) =
          (a + b) + 256 * ((rest + rest / 16) &&& mask8 k) := by
        have hsp := land_split 8 ((a + b) + 16 * (b + rest % 16) + 256 * (rest + rest / 16)) (mask8 (k + 1))
        have h256 : (2 : Nat) ^ 8 = 256 := rfl
        have hmod256 : ((a + b) + 16 * (b + rest % 16) + 256 * (rest + rest / 16)) % 256 =
            (a + b) + 16 * (b + rest % 16) := by omega
        have hdiv256 : ((a + b) + 16 * (b + rest % 16) + 256 * (rest + rest / 16)) / 256 =
            rest + rest / 16 := by omega
        rw [h256, hm_mod, hm_div, hmod256, hdiv256, hlow15] at hsp
        exact hsp
      change (a + 16 * b + 256 * rest + (a + 16 * b + 256 * rest) / 16) &&& mask8 (k + 1) =
        bitCountNat 8 n + 256 * pack8 k (n / 256)
      rw [hdiv16, hsum, hstep]
      have hih : (rest + rest / 16) &&& mask8 k = pack8 k (n / 256) := ih (n / 256)
      have hbc8 : bitCountNat 8 n = a + b := by
        have := bitCountNat_add 4 4 n
        simpa [a, b] using this
      rw [hih, hbc8]

/-! ## Stage 4: Carry-Free Byte Summation (`(t3 * 0x0101010101010101) >>> 56`) -/

private theorem pack8_8_sum (n : Nat) :
    let b0 := bitCountNat 8 n
    let b1 := bitCountNat 8 (n / 2 ^ 8)
    let b2 := bitCountNat 8 (n / 2 ^ 16)
    let b3 := bitCountNat 8 (n / 2 ^ 24)
    let b4 := bitCountNat 8 (n / 2 ^ 32)
    let b5 := bitCountNat 8 (n / 2 ^ 40)
    let b6 := bitCountNat 8 (n / 2 ^ 48)
    let b7 := bitCountNat 8 (n / 2 ^ 56)
    pack8 8 n =
      b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7)))))) ∧
    bitCountNat 64 n = b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 := by
  constructor
  · simp only [pack8, Nat.mul_zero, Nat.add_zero, Nat.div_div_eq_div_mul]
  · have h1 := bitCountNat_add 8 56 n
    have h2 := bitCountNat_add 8 48 (n / 2 ^ 8)
    have h3 := bitCountNat_add 8 40 (n / 2 ^ 16)
    have h4 := bitCountNat_add 8 32 (n / 2 ^ 24)
    have h5 := bitCountNat_add 8 24 (n / 2 ^ 32)
    have h6 := bitCountNat_add 8 16 (n / 2 ^ 40)
    have h7 := bitCountNat_add 8 8 (n / 2 ^ 48)
    have d2 : n / 2 ^ 8 / 2 ^ 8 = n / 2 ^ 16 := by rw [Nat.div_div_eq_div_mul]
    have d3 : n / 2 ^ 16 / 2 ^ 8 = n / 2 ^ 24 := by rw [Nat.div_div_eq_div_mul]
    have d4 : n / 2 ^ 24 / 2 ^ 8 = n / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul]
    have d5 : n / 2 ^ 32 / 2 ^ 8 = n / 2 ^ 40 := by rw [Nat.div_div_eq_div_mul]
    have d6 : n / 2 ^ 40 / 2 ^ 8 = n / 2 ^ 48 := by rw [Nat.div_div_eq_div_mul]
    have d7 : n / 2 ^ 48 / 2 ^ 8 = n / 2 ^ 56 := by rw [Nat.div_div_eq_div_mul]
    rw [d2] at h2; rw [d3] at h3; rw [d4] at h4; rw [d5] at h5; rw [d6] at h6; rw [d7] at h7
    have h64 : (8 : Nat) + 56 = 64 := rfl
    have h56 : (8 : Nat) + 48 = 56 := rfl
    have h48 : (8 : Nat) + 40 = 48 := rfl
    have h40 : (8 : Nat) + 32 = 40 := rfl
    have h32 : (8 : Nat) + 24 = 32 := rfl
    have h24 : (8 : Nat) + 16 = 24 := rfl
    have h16 : (8 : Nat) + 8 = 16 := rfl
    rw [h64] at h1; rw [h56] at h2; rw [h48] at h3; rw [h40] at h4
    rw [h32] at h5; rw [h24] at h6; rw [h16] at h7
    omega

private theorem byte_sum_mul_id (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 ≤ 8) (h1 : b1 ≤ 8) (h2 : b2 ≤ 8) (h3 : b3 ≤ 8)
    (h4 : b4 ≤ 8) (h5 : b5 ≤ 8) (h6 : b6 ≤ 8) (h7 : b7 ≤ 8) :
    (((b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))) *
      0x0101010101010101) % 2 ^ 64) / 2 ^ 56 = b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 := by
  let low56 : Nat :=
    b0 + 256 * ((b0 + b1) + 256 * ((b0 + b1 + b2) + 256 * ((b0 + b1 + b2 + b3) +
      256 * ((b0 + b1 + b2 + b3 + b4) + 256 * ((b0 + b1 + b2 + b3 + b4 + b5) +
        256 * (b0 + b1 + b2 + b3 + b4 + b5 + b6))))))
  let total : Nat := b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7
  let hi : Nat :=
    (b1 + b2 + b3 + b4 + b5 + b6 + b7) +
      256 * ((b2 + b3 + b4 + b5 + b6 + b7) +
        256 * ((b3 + b4 + b5 + b6 + b7) +
          256 * ((b4 + b5 + b6 + b7) +
            256 * ((b5 + b6 + b7) +
              256 * ((b6 + b7) + 256 * b7)))))
  have hlow_lt : low56 < 2 ^ 56 := by dsimp [low56]; omega
  have htot_lt : total < 256 := by dsimp [total]; omega
  have hid : (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))) *
      0x0101010101010101 = low56 + 2 ^ 56 * total + 2 ^ 64 * hi := by
    dsimp [low56, total, hi]; omega
  have hmod : (low56 + 2 ^ 56 * total + 2 ^ 64 * hi) % 2 ^ 64 = low56 + 2 ^ 56 * total := by
    have hlt : low56 + 2 ^ 56 * total < 2 ^ 64 := by omega
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hdiv : (low56 + 2 ^ 56 * total) / 2 ^ 56 = total := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
  rw [hid, hmod, hdiv]

private theorem step4_nat (n : Nat) :
    ((pack8 8 n * 0x0101010101010101) % 2 ^ 64) / 2 ^ 56 = bitCountNat 64 n := by
  have ⟨hp, hsum⟩ := pack8_8_sum n
  rw [hp, hsum]
  exact byte_sum_mul_id _ _ _ _ _ _ _ _
    (bitCountNat_le 8 _) (bitCountNat_le 8 _) (bitCountNat_le 8 _) (bitCountNat_le 8 _)
    (bitCountNat_le 8 _) (bitCountNat_le 8 _) (bitCountNat_le 8 _) (bitCountNat_le 8 _)

/-! ## Headline Universal Equivalence Theorems (ALL `2^64` inputs) -/

theorem popcount64_swar_ir_equiv :
    ∀ x : UInt64, popcount64_swar_ir.eval [x] = popcount64_ref x := by
  intro x
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have h4_32 : (4 : Nat) ^ 32 = 2 ^ 64 := by decide
  have hm2 : mask2 32 = (0x5555555555555555 : UInt64).toNat := by decide
  have hm4 : mask4 16 = (0x3333333333333333 : UInt64).toNat := by decide
  have hm8 : mask8 8 = (0x0f0f0f0f0f0f0f0f : UInt64).toNat := by decide
  let t1 : UInt64 := x - ((x >>> ((1 : UInt64) &&& (63 : UInt64))) &&& (0x5555555555555555 : UInt64))
  let t2 : UInt64 := (t1 &&& (0x3333333333333333 : UInt64)) +
                     ((t1 >>> ((2 : UInt64) &&& (63 : UInt64))) &&& (0x3333333333333333 : UInt64))
  let t3 : UInt64 := (t2 + (t2 >>> ((4 : UInt64) &&& (63 : UInt64)))) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  change (t3 * (0x0101010101010101 : UInt64)) >>> ((56 : UInt64) &&& (63 : UInt64)) = popcount64_ref x
  have ht1 : t1.toNat = pack2 32 x.toNat := by
    have ⟨hge, heq⟩ := step1_nat 32 x.toNat (by omega)
    have hrhs : ((x >>> ((1 : UInt64) &&& (63 : UInt64))) &&& (0x5555555555555555 : UInt64)).toNat =
        (x.toNat / 2) &&& mask2 32 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, ← hm2]
      have h1 : (((1 : UInt64) &&& (63 : UInt64)).toNat % 64) = 1 := rfl
      rw [h1, Nat.shiftRight_eq_div_pow]
    have hle : ((x >>> ((1 : UInt64) &&& (63 : UInt64))) &&& (0x5555555555555555 : UInt64)) ≤ x := by
      rw [UInt64.le_iff_toNat_le, hrhs]; exact hge
    dsimp only [t1]
    rw [UInt64.toNat_sub_of_le _ _ hle, hrhs, heq]
  have ht2 : t2.toNat = pack4 16 x.toNat := by
    have ha : (t1 &&& (0x3333333333333333 : UInt64)).toNat = pack2 32 x.toNat &&& mask4 16 := by
      rw [UInt64.toNat_and, ht1, ← hm4]
    have hb : ((t1 >>> ((2 : UInt64) &&& (63 : UInt64))) &&& (0x3333333333333333 : UInt64)).toNat =
        (pack2 32 x.toNat / 4) &&& mask4 16 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, ht1, ← hm4]
      have h2 : (((2 : UInt64) &&& (63 : UInt64)).toNat % 64) = 2 := rfl
      rw [h2, Nat.shiftRight_eq_div_pow]
    have hsum : (pack2 32 x.toNat &&& mask4 16) + ((pack2 32 x.toNat / 4) &&& mask4 16) = pack4 16 x.toNat :=
      step2_nat 16 x.toNat
    have hlt : pack4 16 x.toNat < 2 ^ 64 := by
      have h1 : (pack2 32 x.toNat &&& mask4 16) ≤ mask4 16 := Nat.and_le_right
      have h2 : ((pack2 32 x.toNat / 4) &&& mask4 16) ≤ mask4 16 := Nat.and_le_right
      have hm4val : mask4 16 = 0x3333333333333333 := by decide
      omega
    dsimp only [t2]
    rw [UInt64.toNat_add, ha, hb, hsum, Nat.mod_eq_of_lt hlt]
  have ht3 : t3.toNat = pack8 8 x.toNat := by
    have hshr : (t2 >>> ((4 : UInt64) &&& (63 : UInt64))).toNat = pack4 16 x.toNat / 16 := by
      rw [UInt64.toNat_shiftRight, ht2]
      have h4 : (((4 : UInt64) &&& (63 : UInt64)).toNat % 64) = 4 := rfl
      rw [h4, Nat.shiftRight_eq_div_pow]
    have hadd_lt : t2.toNat + (t2 >>> ((4 : UInt64) &&& (63 : UInt64))).toNat < 2 ^ 64 := by
      have ht2_le : pack4 16 x.toNat ≤ 2 * mask4 16 := by
        have hsum : (pack2 32 x.toNat &&& mask4 16) + ((pack2 32 x.toNat / 4) &&& mask4 16) = pack4 16 x.toNat :=
          step2_nat 16 x.toNat
        have h1 : (pack2 32 x.toNat &&& mask4 16) ≤ mask4 16 := Nat.and_le_right
        have h2 : ((pack2 32 x.toNat / 4) &&& mask4 16) ≤ mask4 16 := Nat.and_le_right
        omega
      have hm4val : mask4 16 = 0x3333333333333333 := by decide
      rw [ht2, hshr]; omega
    have hadd : (t2 + (t2 >>> ((4 : UInt64) &&& (63 : UInt64)))).toNat =
        pack4 16 x.toNat + pack4 16 x.toNat / 16 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hadd_lt, ht2, hshr]
    dsimp only [t3]
    rw [UInt64.toNat_and, hadd, ← hm8]
    exact step3_nat 8 x.toNat
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, ht3]
  have h56 : (((56 : UInt64) &&& (63 : UInt64)).toNat % 64) = 56 := rfl
  rw [h56, Nat.shiftRight_eq_div_pow]
  have hmul : (0x0101010101010101 : UInt64).toNat = 0x0101010101010101 := rfl
  rw [hmul, step4_nat x.toNat]
  dsimp [popcount64_ref]
  have hbc_lt : bitCountNat 64 x.toNat < 2 ^ 64 := by
    have := bitCountNat_le 64 x.toNat; omega
  rw [UInt64.toNat_ofNat_of_lt' hbc_lt]

theorem popcount64_swar_opt_equiv :
    ∀ x : UInt64, popcount64_swar_opt x = popcount64_ref x := by
  intro x
  have h := popcount64_swar_ir_equiv x
  simpa [popcount64_swar_opt, popcount64_swar_ir, Expr64.eval] using h

end VeriCKernels.PopcountSWAR

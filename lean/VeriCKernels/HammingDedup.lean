import VeriCKernels.PopcountSWAR

/-!
# VeriCKernels.HammingDedup — Universally Verified 64-bit SimHash 4-Band Pigeonhole Deduplication

Motivated by large-scale near-duplicate text and code dataset deduplication:
replacing $O(N^2)$ pairwise Hamming scans with a **4-band 16-bit LSH multi-index** (Charikar / Manku)
plus our Lean-emitted branchless SWAR `popcount64`.

Proves universally over ALL `x, y : UInt64` and ALL hash lists (zero `sorry`, zero `native_decide`,
standard Lean axioms only):
1. `hamming_band_pigeonhole_4`: Whenever `hammingDist64 x y ≤ 3`, at least ONE of the 4 disjoint
   16-bit bands of `x` and `y` MUST be strictly equal (`band16 x b = band16 y b`)!
2. `bandFilter_zero_false_negatives`: Filtering any dataset `hashes : List UInt64` down to only
   entries sharing ≥ 1 16-bit band with query `q` produces the **EXACT SAME** list of
   near-duplicates (`hammingDist64 q h ≤ 3`) as scanning the entire dataset!
-/

namespace VeriCKernels.HammingDedup

open VeriCKernels.PopcountSWAR

/-- Exact 64-bit Hamming distance powered by our Lean-proved branchless SWAR popcount. -/
@[inline] def hammingDist64 (x y : UInt64) : UInt64 :=
  popcount64_swar_opt (x ^^^ y)

/-- Extract the `b`-th 16-bit band (`b ∈ {0, 1, 2, 3}`) of a 64-bit SimHash. -/
@[inline] def band16 (x : UInt64) (b : Fin 4) : UInt16 :=
  ((x >>> UInt64.ofNat (16 * b.1)) &&& 0xFFFF).toUInt16

/-- True iff `x` and `y` collide in at least one of the 4 disjoint 16-bit bands. -/
@[inline] def sharesBand16 (x y : UInt64) : Bool :=
  (band16 x 0 == band16 y 0) ||
  (band16 x 1 == band16 y 1) ||
  (band16 x 2 == band16 y 2) ||
  (band16 x 3 == band16 y 3)

/-! ## Helper Arithmetic Lemmas -/

private theorem bitCountNat_add_helper (a b n : Nat) :
    bitCountNat (a + b) n = bitCountNat a n + bitCountNat b (n / 2 ^ a) := by
  induction a generalizing n with
  | zero => simp [bitCountNat]
  | succ a ih =>
      rw [Nat.succ_add, bitCountNat, bitCountNat, ih (n / 2)]
      have hdiv : n / 2 / 2 ^ a = n / 2 ^ (a + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hdiv, Nat.add_assoc]

private theorem bitCountNat_zero_imp_mod_zero (k n : Nat) (h : bitCountNat k n = 0) :
    n % 2 ^ k = 0 := by
  induction k generalizing n with
  | zero => exact Nat.mod_one n
  | succ k ih =>
      simp only [bitCountNat] at h
      have h0 : n % 2 = 0 := by omega
      have hrest : bitCountNat k (n / 2) = 0 := by omega
      have hmod := ih (n / 2) hrest
      have hdiv : n = 2 * (n / 2) := by omega
      rw [hdiv, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_mod_mul_left, hmod, Nat.mul_zero]

private theorem xor_zero_band_imp_eq (x y : UInt64) (b : Fin 4)
    (hzero : ((x ^^^ y).toNat / 2 ^ (16 * b.1)) % 2 ^ 16 = 0) :
    band16 x b = band16 y b := by
  dsimp only [band16]
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq; intro i
  have hshift_lt : 16 * b.1 < 64 := by omega
  have hshift_mod : (UInt64.ofNat (16 * b.1)).toNat % 64 = 16 * b.1 := by
    have hsz : 16 * b.1 < UInt64.size := by show 16 * b.1 < 2 ^ 64; omega
    rw [UInt64.toNat_ofNat_of_lt' hsz, Nat.mod_eq_of_lt hshift_lt]
  have hband_nat : ∀ u : UInt64,
      (((u >>> UInt64.ofNat (16 * b.1)) &&& (0xFFFF : UInt64)).toUInt16).toNat =
        (u.toNat / 2 ^ (16 * b.1)) % 2 ^ 16 := by
    intro u
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, UInt64.toNat_shiftRight, hshift_mod,
        Nat.shiftRight_eq_div_pow]
    have hffff : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := rfl
    rw [hffff, Nat.and_two_pow_sub_one_eq_mod]
    have hlt : (u.toNat / 2 ^ (16 * b.1)) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    exact Nat.mod_eq_of_lt hlt
  rw [hband_nat x, hband_nat y]
  by_cases hi : i < 16
  · have hxorb : (((x ^^^ y).toNat / 2 ^ (16 * b.1)) % 2 ^ 16).testBit i = false := by
      rw [hzero, Nat.zero_testBit]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow,
        UInt64.toNat_xor, Nat.testBit_xor] at hxorb
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
        Bool.true_and, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    cases hx : x.toNat.testBit (i + 16 * b.1) <;> cases hy : y.toNat.testBit (i + 16 * b.1)
    · rfl
    · rw [hx, hy] at hxorb; exact Bool.noConfusion hxorb
    · rw [hx, hy] at hxorb; exact Bool.noConfusion hxorb
    · rfl
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_false hi,
        Bool.false_and, Bool.false_and]

/-! ## Headline Theorem 1: 4-Band Pigeonhole Principle (`Hamming ≤ 3 ⇒ ≥ 1 Identical 16-bit Band`) -/

theorem hamming_band_pigeonhole_4 (x y : UInt64)
    (hdist : (hammingDist64 x y).toNat ≤ 3) :
    ∃ b : Fin 4, band16 x b = band16 y b := by
  have heq : hammingDist64 x y = popcount64_ref (x ^^^ y) := popcount64_swar_opt_equiv (x ^^^ y)
  rw [heq] at hdist
  dsimp only [popcount64_ref] at hdist
  have hbc_lt : bitCountNat 64 (x ^^^ y).toNat < 2 ^ 64 := by
    have h64 : bitCountNat 64 (x ^^^ y).toNat ≤ 64 := by
      have hle : ∀ k n, bitCountNat k n ≤ k := by
        intro k; induction k with
        | zero => intro _; simp [bitCountNat]
        | succ k ih => intro n; simp only [bitCountNat]; have := ih (n / 2); omega
      exact hle 64 _
    omega
  have hsz : bitCountNat 64 (x ^^^ y).toNat < UInt64.size := hbc_lt
  rw [UInt64.toNat_ofNat_of_lt' hsz] at hdist
  -- Split 64-bit popcount into four disjoint 16-bit bands
  let w := (x ^^^ y).toNat
  have h1 := bitCountNat_add_helper 16 48 w
  have h2 := bitCountNat_add_helper 16 32 (w / 2 ^ 16)
  have h3 := bitCountNat_add_helper 16 16 (w / 2 ^ 32)
  have d2 : w / 2 ^ 16 / 2 ^ 16 = w / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul]
  have d3 : w / 2 ^ 32 / 2 ^ 16 = w / 2 ^ 48 := by rw [Nat.div_div_eq_div_mul]
  rw [d2] at h2; rw [d3] at h3
  have hsum : bitCountNat 64 w =
      bitCountNat 16 w + bitCountNat 16 (w / 2 ^ 16) +
      bitCountNat 16 (w / 2 ^ 32) + bitCountNat 16 (w / 2 ^ 48) := by
    have e64 : (16 : Nat) + 48 = 64 := rfl
    have e48 : (16 : Nat) + 32 = 48 := rfl
    have e32 : (16 : Nat) + 16 = 32 := rfl
    rw [e64] at h1; rw [e48] at h2; rw [e32] at h3
    omega
  -- Pigeonhole: 4 non-negative integers summing to ≤ 3 → at least one MUST be 0!
  have hpig : bitCountNat 16 w = 0 ∨ bitCountNat 16 (w / 2 ^ 16) = 0 ∨
              bitCountNat 16 (w / 2 ^ 32) = 0 ∨ bitCountNat 16 (w / 2 ^ 48) = 0 := by
    change bitCountNat 64 w ≤ 3 at hdist
    omega
  rcases hpig with h0 | h1' | h2' | h3'
  · refine ⟨0, xor_zero_band_imp_eq x y 0 ?_⟩
    simpa [w] using bitCountNat_zero_imp_mod_zero 16 w h0
  · refine ⟨1, xor_zero_band_imp_eq x y 1 ?_⟩
    simpa [w] using bitCountNat_zero_imp_mod_zero 16 (w / 2 ^ 16) h1'
  · refine ⟨2, xor_zero_band_imp_eq x y 2 ?_⟩
    simpa [w] using bitCountNat_zero_imp_mod_zero 16 (w / 2 ^ 32) h2'
  · refine ⟨3, xor_zero_band_imp_eq x y 3 ?_⟩
    have h48 : 16 * (3 : Fin 4).1 = 48 := rfl
    rw [h48]
    exact bitCountNat_zero_imp_mod_zero 16 (w / 2 ^ 48) h3'

/-! ## Headline Theorem 2: Multi-Band Candidate Index Has ZERO False Negatives -/

/-- Reference $O(N)$ full scan for all near-duplicates within Hamming distance ≤ 3. -/
def nearDupsRef (q : UInt64) (hashes : List UInt64) : List UInt64 :=
  hashes.filter (fun h => decide (hammingDist64 q h ≤ 3))

/-- Evolved 4-band LSH filter: only computes Hamming distance on band-colliding candidates. -/
def nearDupsOpt (q : UInt64) (hashes : List UInt64) : List UInt64 :=
  (hashes.filter (fun h => sharesBand16 q h)).filter (fun h => decide (hammingDist64 q h ≤ 3))

theorem sharesBand16_of_hamming_le3 (x y : UInt64) (h : hammingDist64 x y ≤ 3) :
    sharesBand16 x y = true := by
  have hnat : (hammingDist64 x y).toNat ≤ 3 := UInt64.le_iff_toNat_le.mp h
  obtain ⟨⟨b, hb⟩, heq⟩ := hamming_band_pigeonhole_4 x y hnat
  dsimp only [sharesBand16]
  simp only [Bool.or_eq_true, beq_iff_eq]
  match b, hb with
  | 0, _ => exact Or.inl (Or.inl (Or.inl heq))
  | 1, _ => exact Or.inl (Or.inl (Or.inr heq))
  | 2, _ => exact Or.inl (Or.inr heq)
  | 3, _ => exact Or.inr heq

theorem nearDupsOpt_equiv (q : UInt64) (hashes : List UInt64) :
    nearDupsOpt q hashes = nearDupsRef q hashes := by
  induction hashes with
  | nil => rfl
  | cons h rest ih =>
      dsimp only [nearDupsOpt, nearDupsRef] at ih ⊢
      simp only [List.filter_cons]
      by_cases hd : hammingDist64 q h ≤ 3
      · have hs : sharesBand16 q h = true := sharesBand16_of_hamming_le3 q h hd
        have hb : decide (hammingDist64 q h ≤ 3) = true := decide_eq_true hd
        simp [hs, hb, ih]
      · have hb : decide (hammingDist64 q h ≤ 3) = false := decide_eq_false hd
        cases hs : sharesBand16 q h <;> simp [hb, ih]

end VeriCKernels.HammingDedup

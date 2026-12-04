import VeriCKernels.VeriC

/-!
# VeriCKernels.BitRev64 — Universal 64-bit SWAR Butterfly Bit-Reversal Equivalence

Proves universally over ALL `2^64` inputs (zero SAT, zero `bv_decide`, zero `native_decide`,
zero `sorry`, standard Lean axioms only) that the 6-stage branchless SWAR butterfly bit-reversal
(`swap1 -> swap2 -> swap4 -> swap8 -> swap16 -> swap32`) is bit-for-bit identical to the
64-iteration loop specification `bitrev64_ref`, and emits verified C99 directly via `VeriC.Expr64`.
-/

namespace VeriCKernels.BitRev64

open VeriCKernels.VeriC

/-- Reference specification: 64-iteration bit-by-bit reversal loop. -/
def bitrev64_ref (x : UInt64) : UInt64 :=
  let rec go (i : Nat) (acc : UInt64) : UInt64 :=
    match i with
    | 0 => acc
    | k + 1 =>
        let bitIdx := 63 - k
        let b := (x >>> UInt64.ofNat bitIdx) &&& 1
        go k ((acc <<< 1) ||| b)
  go 64 0

/-- 6-stage branchless SWAR butterfly bit reversal in `VeriC.Expr64` (De Bruijn indexed). -/
def bitrev64_swar_ir : Expr64 :=
  .letB (.bor (.band (.shr (.var 0) 1)  (.const 0x5555555555555555))
              (.shl  (.band (.var 0)    (.const 0x5555555555555555)) 1)) <|
  .letB (.bor (.band (.shr (.var 0) 2)  (.const 0x3333333333333333))
              (.shl  (.band (.var 0)    (.const 0x3333333333333333)) 2)) <|
  .letB (.bor (.band (.shr (.var 0) 4)  (.const 0x0F0F0F0F0F0F0F0F))
              (.shl  (.band (.var 0)    (.const 0x0F0F0F0F0F0F0F0F)) 4)) <|
  .letB (.bor (.band (.shr (.var 0) 8)  (.const 0x00FF00FF00FF00FF))
              (.shl  (.band (.var 0)    (.const 0x00FF00FF00FF00FF)) 8)) <|
  .letB (.bor (.band (.shr (.var 0) 16) (.const 0x0000FFFF0000FFFF))
              (.shl  (.band (.var 0)    (.const 0x0000FFFF0000FFFF)) 16)) <|
  .bor (.shr (.var 0) 32) (.shl (.var 0) 32)

/-- Lean executable form of the 6-stage SWAR butterfly bit reversal. -/
def bitrev64_swar (x : UInt64) : UInt64 :=
  let x1 : UInt64 := ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64)) |||
                     ((x &&& (0x5555555555555555 : UInt64)) <<< (1 : UInt64))
  let x2 : UInt64 := ((x1 >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64)) |||
                     ((x1 &&& (0x3333333333333333 : UInt64)) <<< (2 : UInt64))
  let x3 : UInt64 := ((x2 >>> (4 : UInt64)) &&& (0x0F0F0F0F0F0F0F0F : UInt64)) |||
                     ((x2 &&& (0x0F0F0F0F0F0F0F0F : UInt64)) <<< (4 : UInt64))
  let x4 : UInt64 := ((x3 >>> (8 : UInt64)) &&& (0x00FF00FF00FF00FF : UInt64)) |||
                     ((x3 &&& (0x00FF00FF00FF00FF : UInt64)) <<< (8 : UInt64))
  let x5 : UInt64 := ((x4 >>> (16 : UInt64)) &&& (0x0000FFFF0000FFFF : UInt64)) |||
                     ((x4 &&& (0x0000FFFF0000FFFF : UInt64)) <<< (16 : UInt64))
  (x5 >>> (32 : UInt64)) ||| (x5 <<< (32 : UInt64))

private def idxMap (s i : Nat) : Nat :=
  if i % (2 * s) < s then i + s else i - s

private theorem bv_getLsbD_ge64 (v : BitVec 64) (j : Nat) (hj : 64 ≤ j) :
    v.getLsbD j = false := by
  have hlt : v.toNat < 2 ^ 64 := v.isLt
  have hpow : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  change Nat.testBit v.toNat j = false
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]
  rfl

private theorem swap_stage_bit (v mask : BitVec 64) (s : Nat)
    (hcheck : ∀ i : Fin 64,
      (mask.getLsbD i.val = decide (i.val % (2 * s) < s)) ∧
      (i.val % (2 * s) < s → s ≤ i.val → mask.getLsbD (i.val - s) = false) ∧
      (¬ (i.val % (2 * s) < s) → s ≤ i.val ∧ mask.getLsbD (i.val - s) = true))
    (i : Nat) (hi : i < 64) :
    (((v >>> s) &&& mask) ||| ((v &&& mask) <<< s)).getLsbD i =
      v.getLsbD (idxMap s i) := by
  have hc := hcheck ⟨i, hi⟩
  rcases hc with ⟨hm_i, hm_lo, hm_hi⟩
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, idxMap]
  by_cases hlt : i % (2 * s) < s
  · rw [ite_eq_left hlt]
    have hmi : mask.getLsbD i = true := by rw [hm_i]; exact decide_eq_true hlt
    have hadd : s + i = i + s := Nat.add_comm s i
    by_cases hge : i < s
    · simp [hmi, hge, hadd]
    · have hge' : s ≤ i := by omega
      have hms : mask.getLsbD (i - s) = false := hm_lo hlt hge'
      simp [hmi, hms, hadd]
  · rw [ite_eq_right hlt]
    have hmi : mask.getLsbD i = false := by rw [hm_i]; exact decide_eq_false hlt
    have ⟨hge, hms⟩ := hm_hi hlt
    dsimp only at hge hms
    have hnlt : ¬ (i < s) := by omega
    simp [hmi, hms, hnlt]

private theorem swap32_bit (v : BitVec 64) (i : Nat) (hi : i < 64) :
    ((v >>> 32) ||| (v <<< 32)).getLsbD i = v.getLsbD (if i < 32 then i + 32 else i - 32) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · rw [ite_eq_left h]
    have hadd : 32 + i = i + 32 := Nat.add_comm 32 i
    simp [h, hadd]
  · rw [ite_eq_right h]
    have hout : v.getLsbD (32 + i) = false := bv_getLsbD_ge64 v (32 + i) (by omega)
    simp [h, hout]

private theorem idxMap_comp_eq_63_sub :
    ∀ i : Fin 64,
      idxMap 1 (idxMap 2 (idxMap 4 (idxMap 8 (idxMap 16 (if i.val < 32 then i.val + 32 else i.val - 32))))) =
        63 - i.val := by
  decide

private theorem ui64_shr_bv (u : UInt64) (k : Nat) (hk : k < 64) :
    (u >>> UInt64.ofNat k).toBitVec = u.toBitVec >>> k := by
  change u.toBitVec >>> ((k % 2 ^ 64) % 64) = u.toBitVec >>> k
  have hk64 : k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk]

private theorem ui64_shl_bv (u : UInt64) (k : Nat) (hk : k < 64) :
    (u <<< UInt64.ofNat k).toBitVec = u.toBitVec <<< k := by
  change u.toBitVec <<< ((k % 2 ^ 64) % 64) = u.toBitVec <<< k
  have hk64 : k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk]

private theorem idxMap_lt64 (s : Nat) (h : ∀ j : Fin 64, idxMap s j.val < 64)
    (j : Nat) (hj : j < 64) : idxMap s j < 64 := h ⟨j, hj⟩

private theorem stage_swar_ui64 (u m : UInt64) (s : Nat) (hs : s < 64)
    (hcheck : ∀ i : Fin 64,
      (m.toBitVec.getLsbD i.val = decide (i.val % (2 * s) < s)) ∧
      (i.val % (2 * s) < s → s ≤ i.val → m.toBitVec.getLsbD (i.val - s) = false) ∧
      (¬ (i.val % (2 * s) < s) → s ≤ i.val ∧ m.toBitVec.getLsbD (i.val - s) = true))
    (i : Nat) (hi : i < 64) :
    ((((u >>> UInt64.ofNat s) &&& m) ||| ((u &&& m) <<< UInt64.ofNat s)).toBitVec.getLsbD i) =
      u.toBitVec.getLsbD (idxMap s i) := by
  change (((u >>> UInt64.ofNat s).toBitVec &&& m.toBitVec) |||
          ((u &&& m) <<< UInt64.ofNat s).toBitVec).getLsbD i = _
  rw [ui64_shr_bv u s hs, ui64_shl_bv (u &&& m) s hs]
  exact swap_stage_bit u.toBitVec m.toBitVec s hcheck i hi

/-- Headline Theorem 1: Bit `i` of 6-stage SWAR butterfly equals bit `63 - i` of `x` for ALL `x : UInt64`. -/
theorem bitrev64_swar_bit (x : UInt64) (i : Nat) (hi : i < 64) :
    (bitrev64_swar x).toBitVec.getLsbD i = x.toBitVec.getLsbD (63 - i) := by
  dsimp only [bitrev64_swar]
  let x1 : UInt64 := ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64)) |||
                     ((x &&& (0x5555555555555555 : UInt64)) <<< (1 : UInt64))
  let x2 : UInt64 := ((x1 >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64)) |||
                     ((x1 &&& (0x3333333333333333 : UInt64)) <<< (2 : UInt64))
  let x3 : UInt64 := ((x2 >>> (4 : UInt64)) &&& (0x0F0F0F0F0F0F0F0F : UInt64)) |||
                     ((x2 &&& (0x0F0F0F0F0F0F0F0F : UInt64)) <<< (4 : UInt64))
  let x4 : UInt64 := ((x3 >>> (8 : UInt64)) &&& (0x00FF00FF00FF00FF : UInt64)) |||
                     ((x3 &&& (0x00FF00FF00FF00FF : UInt64)) <<< (8 : UInt64))
  let x5 : UInt64 := ((x4 >>> (16 : UInt64)) &&& (0x0000FFFF0000FFFF : UInt64)) |||
                     ((x4 &&& (0x0000FFFF0000FFFF : UInt64)) <<< (16 : UInt64))
  have h32 : ((x5 >>> (32 : UInt64)) ||| (x5 <<< (32 : UInt64))).toBitVec.getLsbD i =
      x5.toBitVec.getLsbD (if i < 32 then i + 32 else i - 32) := by
    change ((x5 >>> UInt64.ofNat 32).toBitVec ||| (x5 <<< UInt64.ofNat 32).toBitVec).getLsbD i = _
    rw [ui64_shr_bv x5 32 (by decide), ui64_shl_bv x5 32 (by decide)]
    exact swap32_bit x5.toBitVec i hi
  let j5 := if i < 32 then i + 32 else i - 32
  have hj5 : j5 < 64 := by dsimp [j5]; split <;> omega
  have hj4 : idxMap 16 j5 < 64 := idxMap_lt64 16 (by decide) j5 hj5
  have hj3 : idxMap 8 (idxMap 16 j5) < 64 := idxMap_lt64 8 (by decide) _ hj4
  have hj2 : idxMap 4 (idxMap 8 (idxMap 16 j5)) < 64 := idxMap_lt64 4 (by decide) _ hj3
  have hj1 : idxMap 2 (idxMap 4 (idxMap 8 (idxMap 16 j5))) < 64 := idxMap_lt64 2 (by decide) _ hj2
  have h16 := stage_swar_ui64 x4 0x0000FFFF0000FFFF 16 (by decide) (by decide) j5 hj5
  have h8  := stage_swar_ui64 x3 0x00FF00FF00FF00FF 8  (by decide) (by decide) (idxMap 16 j5) hj4
  have h4  := stage_swar_ui64 x2 0x0F0F0F0F0F0F0F0F 4  (by decide) (by decide) (idxMap 8 (idxMap 16 j5)) hj3
  have h2  := stage_swar_ui64 x1 0x3333333333333333 2  (by decide) (by decide) (idxMap 4 (idxMap 8 (idxMap 16 j5))) hj2
  have h1  := stage_swar_ui64 x  0x5555555555555555 1  (by decide) (by decide) (idxMap 2 (idxMap 4 (idxMap 8 (idxMap 16 j5)))) hj1
  change ((x5 >>> (32 : UInt64)) ||| (x5 <<< (32 : UInt64))).toBitVec.getLsbD i = _
  rw [h32]
  change x5.toBitVec.getLsbD j5 = _
  rw [show x5 = (((x4 >>> UInt64.ofNat 16) &&& 0x0000FFFF0000FFFF) ||| ((x4 &&& 0x0000FFFF0000FFFF) <<< UInt64.ofNat 16)) from rfl, h16]
  rw [show x4 = (((x3 >>> UInt64.ofNat 8) &&& 0x00FF00FF00FF00FF) ||| ((x3 &&& 0x00FF00FF00FF00FF) <<< UInt64.ofNat 8)) from rfl, h8]
  rw [show x3 = (((x2 >>> UInt64.ofNat 4) &&& 0x0F0F0F0F0F0F0F0F) ||| ((x2 &&& 0x0F0F0F0F0F0F0F0F) <<< UInt64.ofNat 4)) from rfl, h4]
  rw [show x2 = (((x1 >>> UInt64.ofNat 2) &&& 0x3333333333333333) ||| ((x1 &&& 0x3333333333333333) <<< UInt64.ofNat 2)) from rfl, h2]
  rw [show x1 = (((x  >>> UInt64.ofNat 1) &&& 0x5555555555555555) ||| ((x  &&& 0x5555555555555555) <<< UInt64.ofNat 1)) from rfl, h1]
  have hcomp := idxMap_comp_eq_63_sub ⟨i, hi⟩
  simpa [j5] using congrArg x.toBitVec.getLsbD hcomp

private theorem bitrev64_ref_go_bit (x : UInt64) :
    ∀ (k : Nat), k ≤ 64 → ∀ (acc : UInt64) (i : Nat), i < 64 →
      (bitrev64_ref.go x k acc).toBitVec.getLsbD i =
        if i < k then x.toBitVec.getLsbD (63 - i) else acc.toBitVec.getLsbD (i - k) := by
  intro k
  induction k with
  | zero =>
      intro _ acc i _
      simp [bitrev64_ref.go]
  | succ k ih =>
      intro hk acc i hi
      unfold bitrev64_ref.go
      rw [ih (by omega) _ i hi]
      by_cases hlt : i < k
      · have hlt' : i < k + 1 := by omega
        rw [ite_eq_left hlt, ite_eq_left hlt']
      · rw [ite_eq_right hlt]
        have hstep : (((acc <<< (1 : UInt64)) ||| ((x >>> UInt64.ofNat (63 - k)) &&& (1 : UInt64))).toBitVec.getLsbD (i - k)) =
            if i = k then x.toBitVec.getLsbD (63 - k) else acc.toBitVec.getLsbD (i - (k + 1)) := by
          have hik : i - k < 64 := by omega
          change ((acc <<< UInt64.ofNat 1).toBitVec ||| ((x >>> UInt64.ofNat (63 - k)).toBitVec &&& (1 : BitVec 64))).getLsbD (i - k) = _
          rw [ui64_shl_bv acc 1 (by decide), ui64_shr_bv x (63 - k) (by omega)]
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
                     BitVec.getLsbD_ushiftRight, hik, decide_true, Bool.true_and]
          by_cases heq : i = k
          · subst heq
            have h0 : i - i = 0 := Nat.sub_self i
            rw [ite_eq_left rfl, h0]
            simp
          · rw [ite_eq_right heq]
            have hnot1 : ¬ (i - k < 1) := by omega
            have hne0 : ¬ (i - k = 0) := by omega
            have hsub : i - k - 1 = i - (k + 1) := by omega
            simp [hnot1, hne0, hsub]
        rw [hstep]
        by_cases heq : i = k
        · subst heq
          have hlt' : i < i + 1 := by omega
          rw [ite_eq_left rfl, ite_eq_left hlt']
        · have hnot' : ¬ (i < k + 1) := by omega
          rw [ite_eq_right heq, ite_eq_right hnot']

/-- Headline Theorem 2: 6-stage SWAR butterfly equals 64-iteration reference loop over ALL `2^64` inputs. -/
theorem bitrev64_swar_equiv (x : UInt64) :
    bitrev64_swar x = bitrev64_ref x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bitrev64_swar_bit x i hi]
  have h1 := bitrev64_ref_go_bit x 64 (Nat.le_refl 64) 0 i hi
  rw [ite_eq_left hi] at h1
  exact h1.symm

/-- Headline Theorem 3: Certified `VeriC` IR equivalence over ALL `2^64` inputs. -/
theorem bitrev64_swar_ir_equiv (x : UInt64) :
    bitrev64_swar_ir.eval [x] = bitrev64_ref x := by
  have h1 : bitrev64_swar_ir.eval [x] = bitrev64_swar x := rfl
  rw [h1]
  exact bitrev64_swar_equiv x

end VeriCKernels.BitRev64

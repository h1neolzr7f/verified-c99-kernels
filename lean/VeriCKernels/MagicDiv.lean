import VeriCKernels.VeriC

/-!
# VeriCKernels.MagicDiv — Universally Verified Granlund–Montgomery Divisionless Arithmetic

Proves universally over ALL `2^32` inputs (`∀ x : UInt32`, zero `sorry`, zero `native_decide`,
standard axioms only) that multiply-shift `VeriC.Expr32` kernels match exact unsigned division
and remainder for key systems constants:
- `d = 10`  (decimal formatting / `itoa` hot loop)
- `d = 60`  (timestamp / calendar decomposition)
- `d = 251` (largest prime < 256; hash tables & GF(251) modular arithmetic)
-/

namespace VeriCKernels.MagicDiv

open VeriCKernels.VeriC

/-- Reference specifications (exact hardware division / remainder). -/
def div10_ref (x : UInt32) : UInt32 := x / 10
def mod10_ref (x : UInt32) : UInt32 := x % 10
def div60_ref (x : UInt32) : UInt32 := x / 60
def mod60_ref (x : UInt32) : UInt32 := x % 60
def div251_ref (x : UInt32) : UInt32 := x / 251
def mod251_ref (x : UInt32) : UInt32 := x % 251

/-- Evolved divisionless `VeriC.Expr32` kernels (Granlund–Montgomery magic multipliers). -/
def div10_ir : Expr32 :=
  .mulShr (.var 0) 0xcccccccd 35

def mod10_ir : Expr32 :=
  .letB div10_ir (.sub (.var 1) (.mul (.var 0) (.const 10)))

def div60_ir : Expr32 :=
  .mulShr (.var 0) 0x88888889 37

def mod60_ir : Expr32 :=
  .letB div60_ir (.sub (.var 1) (.mul (.var 0) (.const 60)))

def div251_ir : Expr32 :=
  .mulShr (.var 0) 0x828cbfbf 39

def mod251_ir : Expr32 :=
  .letB div251_ir (.sub (.var 1) (.mul (.var 0) (.const 251)))

/-- 33-bit Granlund–Montgomery `add-shift` kernels (for tricky primes like `d = 7`, `d = 37`). -/
def div7_ir : Expr32 :=
  .mulAddShr (.var 0) 0x24924925 2

def mod7_ir : Expr32 :=
  .letB div7_ir (.sub (.var 1) (.mul (.var 0) (.const 7)))

def div37_ir : Expr32 :=
  .mulAddShr (.var 0) 0xbacf914d 5

def mod37_ir : Expr32 :=
  .letB div37_ir (.sub (.var 1) (.mul (.var 0) (.const 37)))

/-- Executable Lean wrappers for direct benchmarking against C. -/
@[inline] def div10_opt (x : UInt32) : UInt32 :=
  ((x.toUInt64 * 0xcccccccd) >>> 35).toUInt32

@[inline] def mod10_opt (x : UInt32) : UInt32 :=
  x - div10_opt x * 10

@[inline] def div60_opt (x : UInt32) : UInt32 :=
  ((x.toUInt64 * 0x88888889) >>> 37).toUInt32

@[inline] def mod60_opt (x : UInt32) : UInt32 :=
  x - div60_opt x * 60

@[inline] def div251_opt (x : UInt32) : UInt32 :=
  ((x.toUInt64 * 0x828cbfbf) >>> 39).toUInt32

@[inline] def mod251_opt (x : UInt32) : UInt32 :=
  x - div251_opt x * 251

/-! ## General Granlund–Montgomery Arithmetic Theorem (for any `d`, `m`, `s`) -/

private theorem mulShr_eq_div_nat (x d m s : Nat)
    (hd : 0 < d)
    (hx : x < 2 ^ 32)
    (hlow : 2 ^ s ≤ m * d)
    (hhigh : m * d < 2 ^ s + 2 ^ (s - 32))
    (hs : 32 ≤ s) :
    (x * m) / 2 ^ s = x / d := by
  have h1 : x * 2 ^ s ≤ x * (m * d) := Nat.mul_le_mul_left x hlow
  have hpow : 2 ^ s = 2 ^ 32 * 2 ^ (s - 32) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hs]
  have h2 : x * (m * d) < x * 2 ^ s + 2 ^ s := by
    have hxle : x * 2 ^ (s - 32) < 2 ^ s := by
      rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    by_cases hx0 : x = 0
    · subst hx0; simp; exact Nat.two_pow_pos s
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hmul : x * (m * d) < x * (2 ^ s + 2 ^ (s - 32)) :=
        Nat.mul_lt_mul_of_pos_left hhigh hxpos
      rw [Nat.mul_add] at hmul
      omega
  have hq_def : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
  have hr_lt : x % d < d := Nat.mod_lt x hd
  have hcomm_xmd : x * (m * d) = d * (x * m) := by
    rw [Nat.mul_comm x (m * d), Nat.mul_comm m d, Nat.mul_assoc, Nat.mul_comm m x]
  have hlo : (x / d) * 2 ^ s ≤ x * m := by
    have hmul : d * (x / d) * 2 ^ s ≤ d * (x * m) := by
      have hstep : d * (x / d) * 2 ^ s ≤ x * 2 ^ s := by
        apply Nat.mul_le_mul_right; omega
      have hstep2 : x * 2 ^ s ≤ d * (x * m) := by
        rw [← hcomm_xmd]; exact h1
      exact Nat.le_trans hstep hstep2
    have hmul' : d * ((x / d) * 2 ^ s) ≤ d * (x * m) := by
      simpa [Nat.mul_assoc] using hmul
    exact Nat.le_of_mul_le_mul_left hmul' hd
  have hhi : x * m < (x / d + 1) * 2 ^ s := by
    have hmul : d * (x * m) < d * ((x / d + 1) * 2 ^ s) := by
      rw [← hcomm_xmd]
      have hxlt : x + 1 ≤ d * (x / d + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2' : (x + 1) * 2 ^ s ≤ d * (x / d + 1) * 2 ^ s :=
        Nat.mul_le_mul_right _ hxlt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h2'
      exact Nat.lt_of_lt_of_le h2 h2'
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiv_ge : x / d ≤ (x * m) / 2 ^ s :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr hlo
  have hdiv_lt : (x * m) / 2 ^ s < x / d + 1 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr hhi
  omega

theorem ui32_mulShr_eq_div (x : UInt32) (d : UInt32) (m s : UInt64)
    (hd : 0 < d.toNat)
    (hm : m.toNat < 2 ^ 32)
    (hs1 : 32 ≤ s.toNat)
    (hs2 : s.toNat < 64)
    (hmask : (s &&& 63).toNat = s.toNat)
    (hlow : 2 ^ s.toNat ≤ m.toNat * d.toNat)
    (hhigh : m.toNat * d.toNat < 2 ^ s.toNat + 2 ^ (s.toNat - 32)) :
    (((x.toUInt64 * m) >>> (s &&& 63)).toUInt32) = x / d := by
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hprod_lt : x.toNat * m.toNat < 2 ^ 64 := by
    have : x.toNat * m.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hm
    simpa using this
  have hnat : (x.toNat * m.toNat) / 2 ^ s.toNat = x.toNat / d.toNat :=
    mulShr_eq_div_nat x.toNat d.toNat m.toNat s.toNat hd hx hlow hhigh hs1
  have hdiv_lt : x.toNat / d.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  apply UInt32.toNat_inj.mp
  have hmul64 : (x.toUInt64 * m).toNat = x.toNat * m.toNat := by
    change (x.toNat * m.toNat) % 2 ^ 64 = x.toNat * m.toNat
    exact Nat.mod_eq_of_lt hprod_lt
  have hshr64 : ((x.toUInt64 * m) >>> (s &&& 63)).toNat = (x.toNat * m.toNat) / 2 ^ s.toNat := by
    rw [UInt64.toNat_shiftRight, hmul64, hmask, Nat.mod_eq_of_lt hs2, Nat.shiftRight_eq_div_pow]
  rw [UInt64.toNat_toUInt32, hshr64, hnat, Nat.mod_eq_of_lt hdiv_lt, UInt32.toNat_div]

theorem ui32_mod_from_div (x d q : UInt32) (hq : q = x / d) :
    x - q * d = x % d := by
  subst hq
  apply UInt32.toNat_inj.mp
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hqmul : (x / d).toNat * d.toNat ≤ x.toNat := by
    change (x.toNat / d.toNat) * d.toNat ≤ x.toNat
    rw [Nat.mul_comm]; exact Nat.mul_div_le x.toNat d.toNat
  have hqd_lt : (x / d).toNat * d.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hqmul hx
  have hmul_eq : ((x / d) * d).toNat = (x.toNat / d.toNat) * d.toNat := by
    change ((x.toNat / d.toNat) * d.toNat) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt hqd_lt
  have hsub : (x - (x / d) * d).toNat = x.toNat - ((x / d) * d).toNat := by
    have hle : ((x / d) * d) ≤ x := by
      rw [UInt32.le_iff_toNat_le, hmul_eq]; exact hqmul
    exact UInt32.toNat_sub_of_le x ((x / d) * d) hle
  rw [hsub, hmul_eq]
  change x.toNat - (x.toNat / d.toNat) * d.toNat = x.toNat % d.toNat
  have := Nat.div_add_mod x.toNat d.toNat
  rw [Nat.mul_comm] at this
  omega

/-! ## Headline Universal Equivalence Theorems (ALL `2^32` inputs) -/

theorem div10_ir_equiv : ∀ x : UInt32, div10_ir.eval [x] = div10_ref x := by
  intro x
  exact ui32_mulShr_eq_div x 10 0xcccccccd 35 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem mod10_ir_equiv : ∀ x : UInt32, mod10_ir.eval [x] = mod10_ref x := by
  intro x
  change x - div10_ir.eval [x] * 10 = x % 10
  exact ui32_mod_from_div x 10 (div10_ir.eval [x]) (div10_ir_equiv x)

theorem div60_ir_equiv : ∀ x : UInt32, div60_ir.eval [x] = div60_ref x := by
  intro x
  exact ui32_mulShr_eq_div x 60 0x88888889 37 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem mod60_ir_equiv : ∀ x : UInt32, mod60_ir.eval [x] = mod60_ref x := by
  intro x
  change x - div60_ir.eval [x] * 60 = x % 60
  exact ui32_mod_from_div x 60 (div60_ir.eval [x]) (div60_ir_equiv x)

theorem div251_ir_equiv : ∀ x : UInt32, div251_ir.eval [x] = div251_ref x := by
  intro x
  exact ui32_mulShr_eq_div x 251 0x828cbfbf 39 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem mod251_ir_equiv : ∀ x : UInt32, mod251_ir.eval [x] = mod251_ref x := by
  intro x
  change x - div251_ir.eval [x] * 251 = x % 251
  exact ui32_mod_from_div x 251 (div251_ir.eval [x]) (div251_ir_equiv x)

/-! ## Universal 33-bit Granlund–Montgomery Add-Shift Theorem (ALL remaining divisors!) -/

theorem ui32_mulAddShr_eq_div (x : UInt32) (d : UInt32) (mlo : UInt64) (sh : UInt32)
    (hd : 0 < d.toNat)
    (hmlo : mlo.toNat < 2 ^ 32)
    (hsh_lt : sh.toNat < 32)
    (hsh_mask : (sh &&& 31).toNat = sh.toNat)
    (hlow : 2 ^ (33 + sh.toNat) ≤ (2 ^ 32 + mlo.toNat) * d.toNat)
    (hhigh : (2 ^ 32 + mlo.toNat) * d.toNat < 2 ^ (33 + sh.toNat) + 2 ^ (1 + sh.toNat)) :
    (let t := ((x.toUInt64 * mlo) >>> 32).toUInt32
     (t + ((x - t) >>> 1)) >>> (sh &&& 31)) = x / d := by
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hprod_lt : x.toNat * mlo.toNat < 2 ^ 64 := by
    have : x.toNat * mlo.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hmlo
    simpa using this
  have hsub_s : (33 + sh.toNat) - 32 = 1 + sh.toNat := by omega
  have hnat : (x.toNat * (2 ^ 32 + mlo.toNat)) / 2 ^ (33 + sh.toNat) = x.toNat / d.toNat := by
    apply mulShr_eq_div_nat x.toNat d.toNat (2 ^ 32 + mlo.toNat) (33 + sh.toNat) hd hx hlow
    · rw [hsub_s]; exact hhigh
    · omega
  let t : UInt32 := ((x.toUInt64 * mlo) >>> 32).toUInt32
  have ht_nat : t.toNat = (x.toNat * mlo.toNat) / 2 ^ 32 := by
    have hmul64 : (x.toUInt64 * mlo).toNat = x.toNat * mlo.toNat := by
      change (x.toNat * mlo.toNat) % 2 ^ 64 = x.toNat * mlo.toNat
      exact Nat.mod_eq_of_lt hprod_lt
    have hshr64 : ((x.toUInt64 * mlo) >>> (32 : UInt64)).toNat = (x.toNat * mlo.toNat) / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight, hmul64]
      have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
      rw [h32, Nat.shiftRight_eq_div_pow]
    have ht_lt : (x.toNat * mlo.toNat) / 2 ^ 32 < 2 ^ 32 := by
      have : x.toNat * mlo.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hmlo
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr this
    dsimp only [t]
    rw [UInt64.toNat_toUInt32, hshr64, Nat.mod_eq_of_lt ht_lt]
  have ht_le_x : t.toNat ≤ x.toNat := by
    rw [ht_nat]
    have hle : x.toNat * mlo.toNat ≤ x.toNat * 2 ^ 32 := Nat.mul_le_mul_left _ (by omega)
    have := Nat.div_le_div_right (c := 2 ^ 32) hle
    rwa [Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 32)] at this
  have ht_le_u : t ≤ x := UInt32.le_iff_toNat_le.mpr ht_le_x
  have hsub_nat : (x - t).toNat = x.toNat - t.toNat := UInt32.toNat_sub_of_le x t ht_le_u
  have hhalf_nat : ((x - t) >>> (1 : UInt32)).toNat = (x.toNat - t.toNat) / 2 := by
    rw [UInt32.toNat_shiftRight, hsub_nat]
    have h1 : (1 : UInt32).toNat % 32 = 1 := rfl
    rw [h1, Nat.shiftRight_eq_div_pow]
  have havg_nat : (t + ((x - t) >>> (1 : UInt32))).toNat = (x.toNat + t.toNat) / 2 := by
    have hsum_eq : t.toNat + (x.toNat - t.toNat) / 2 = (x.toNat + t.toNat) / 2 := by omega
    have hsum_lt : t.toNat + (x.toNat - t.toNat) / 2 < 2 ^ 32 := by omega
    rw [UInt32.toNat_add, hhalf_nat, Nat.mod_eq_of_lt hsum_lt, hsum_eq]
  have hchain : ((x.toNat + t.toNat) / 2) / 2 ^ sh.toNat =
      (x.toNat * (2 ^ 32 + mlo.toNat)) / 2 ^ (33 + sh.toNat) := by
    have hxt : x.toNat + t.toNat = (x.toNat * (2 ^ 32 + mlo.toNat)) / 2 ^ 32 := by
      rw [ht_nat, Nat.mul_add, Nat.add_comm (x.toNat * 2 ^ 32),
          Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32), Nat.add_comm]
    rw [hxt, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    have hpow : 2 ^ 32 * (2 * 2 ^ sh.toNat) = 2 ^ (33 + sh.toNat) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]
    rw [hpow]
  apply UInt32.toNat_inj.mp
  change ((t + ((x - t) >>> (1 : UInt32))) >>> (sh &&& 31)).toNat = (x / d).toNat
  rw [UInt32.toNat_shiftRight, havg_nat, hsh_mask, Nat.mod_eq_of_lt hsh_lt,
      Nat.shiftRight_eq_div_pow, hchain, hnat, UInt32.toNat_div]

theorem ui32_pow2_shr_eq_div (x : UInt32) (k : UInt32) (hk : k.toNat < 32)
    (hmask : (k &&& 31).toNat = k.toNat) :
    x >>> (k &&& 31) = x / UInt32.ofNat (2 ^ k.toNat) := by
  apply UInt32.toNat_inj.mp
  have h2k_lt : 2 ^ k.toNat < UInt32.size := by
    show 2 ^ k.toNat < 2 ^ 32
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  rw [UInt32.toNat_shiftRight, hmask, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow,
      UInt32.toNat_div, UInt32.toNat_ofNat_of_lt' h2k_lt]

theorem div7_ir_equiv : ∀ x : UInt32, div7_ir.eval [x] = x / 7 := by
  intro x
  exact ui32_mulAddShr_eq_div x 7 0x24924925 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem mod7_ir_equiv : ∀ x : UInt32, mod7_ir.eval [x] = x % 7 := by
  intro x
  change x - div7_ir.eval [x] * 7 = x % 7
  exact ui32_mod_from_div x 7 (div7_ir.eval [x]) (div7_ir_equiv x)

theorem div37_ir_equiv : ∀ x : UInt32, div37_ir.eval [x] = x / 37 := by
  intro x
  exact ui32_mulAddShr_eq_div x 37 0xbacf914d 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem mod37_ir_equiv : ∀ x : UInt32, mod37_ir.eval [x] = x % 37 := by
  intro x
  change x - div37_ir.eval [x] * 37 = x % 37
  exact ui32_mod_from_div x 37 (div37_ir.eval [x]) (div37_ir_equiv x)

end VeriCKernels.MagicDiv

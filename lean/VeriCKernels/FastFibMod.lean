/-!
# VeriCKernels.FastFibMod — Universally Verified $O(\log n)$ Modular Fast-Doubling & Binary Exponentiation

Proves universally over ALL `n, m, a : Nat` (zero `sorry`, zero `native_decide`, standard Lean axioms only):
1. `powMod_opt_equiv`: $O(\log n)$ binary square-and-multiply modular exponentiation equals
   $O(n)$ repeated multiplication `a^n % m`.
2. `fibMod_opt_equiv`: $O(\log n)$ fast-doubling modular Fibonacci (`F(2k) = F(k)(2F(k+1)-F(k))`,
   `F(2k+1) = F(k+1)^2 + F(k)^2`, underflow-free mod `m`) equals the $O(n)$ linear Fibonacci recurrence mod `m`.
-/

namespace VeriCKernels.FastFibMod

/-! ## Part 1: Modular Binary Exponentiation ($O(n) \to O(\log n)$) -/

/-- Reference $O(n)$ modular exponentiation. -/
def powMod_ref (a : Nat) : Nat → Nat → Nat
  | 0, m     => 1 % m
  | n + 1, m => (a * powMod_ref a n m) % m

/-- Evolved $O(\log n)$ binary square-and-multiply modular exponentiation. -/
def powMod_opt (a n m : Nat) : Nat :=
  let rec go (base exp acc : Nat) : Nat :=
    if exp = 0 then acc % m
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc % m
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp
  go (a % m) n (1 % m)

private theorem powMod_ref_eq_pow (a n m : Nat) : powMod_ref a n m = a ^ n % m := by
  induction n with
  | zero => simp [powMod_ref]
  | succ n ih =>
      simp only [powMod_ref, ih, Nat.pow_succ]
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl m), ← Nat.mul_mod, Nat.mul_comm]

private theorem powMod_go_inv (m base exp acc : Nat) :
    powMod_opt.go m base exp acc = (acc * base ^ exp) % m := by
  induction exp using Nat.strongRecOn generalizing base acc with
  | ind exp ih =>
      unfold powMod_opt.go
      split
      · rename_i h0
        subst h0; simp
      · rename_i hne
        have hlt : exp / 2 < exp := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
        rw [ih (exp / 2) hlt]
        have hpow_sq : ((base * base) % m) ^ (exp / 2) % m = (base ^ (2 * (exp / 2))) % m := by
          have hsq : base * base = base ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
          rw [hsq, Nat.pow_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl m), ← Nat.pow_mod, ← Nat.pow_mul]
        by_cases hodd : exp % 2 = 1
        · simp only [hodd, ↓reduceIte]
          have hexp : exp = 2 * (exp / 2) + 1 := by omega
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl m), hpow_sq, ← Nat.mul_mod]
          rw [Nat.mul_assoc]
          have hsucc : base * base ^ (2 * (exp / 2)) = base ^ exp := by
            have heq : (2 * (exp / 2)).succ = exp := by omega
            rw [← Nat.pow_succ', heq]
          rw [hsucc]
        · simp only [hodd, ↓reduceIte]
          have hexp : exp = 2 * (exp / 2) := by omega
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl m), hpow_sq, ← Nat.mul_mod, ← hexp]

theorem powMod_opt_equiv (a n m : Nat) : powMod_opt a n m = powMod_ref a n m := by
  rw [powMod_opt, powMod_go_inv, powMod_ref_eq_pow]
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl m), Nat.pow_mod,
    Nat.mod_mod_of_dvd _ (Nat.dvd_refl m), ← Nat.pow_mod, ← Nat.mul_mod, Nat.one_mul]

/-! ## Part 2: Fast-Doubling Modular Fibonacci ($O(n) \to O(\log n)$) -/

/-- Textbook Fibonacci sequence on `Nat`. -/
def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib (n + 1) + fib n

/-- Reference $O(n)$ iterative modular Fibonacci. -/
def fibMod_ref (n m : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, a, _     => a % m
    | k + 1, a, b => go k (b % m) ((a + b) % m)
  go n (0 % m) (1 % m)

/-- Evolved $O(\log n)$ binary fast-doubling modular Fibonacci (underflow-free). -/
def fibPairMod_opt (n m : Nat) : Nat × Nat :=
  if n = 0 then (0 % m, 1 % m)
  else
    let (a, b) := fibPairMod_opt (n / 2) m
    -- c = F(2k) = F(k) * (2*F(k+1) - F(k)) mod m, written underflow-free as (a * (2*b + m - a)) % m
    let c := (a * (2 * b + m - a)) % m
    let d := (a * a + b * b) % m
    if n % 2 = 0 then (c, d) else (d, (c + d) % m)
termination_by n

def fibMod_opt (n m : Nat) : Nat :=
  (fibPairMod_opt n m).1

/-! ### Fibonacci Addition & Doubling Identities -/

private theorem fib_add (a b : Nat) :
    fib (a + b + 1) = fib (a + 1) * fib (b + 1) + fib a * fib b := by
  induction a generalizing b with
  | zero =>
      simp [fib]
  | succ a ih =>
      have h1 : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
      rw [h1, ih (b + 1)]
      have hfb2 : fib (b + 1 + 1) = fib (b + 1) + fib b := rfl
      have hfa2 : fib (a + 1 + 1) = fib (a + 1) + fib a := rfl
      rw [hfb2, hfa2, Nat.mul_add, Nat.add_mul]
      omega

private theorem fib_two_mul_succ (k : Nat) :
    fib (2 * k + 1) = fib k * fib k + fib (k + 1) * fib (k + 1) := by
  have h := fib_add k k
  have hk : k + k + 1 = 2 * k + 1 := by omega
  rw [hk] at h
  omega

private theorem fib_two_mul (k : Nat) :
    fib (2 * k) + fib k * fib k = 2 * fib k * fib (k + 1) := by
  cases k with
  | zero => simp [fib]
  | succ k' =>
      have h := fib_add (k' + 1) k'
      have hidx : k' + 1 + k' + 1 = 2 * (k' + 1) := by omega
      rw [hidx] at h
      have hfk2 : fib (k' + 1 + 1) = fib (k' + 1) + fib k' := rfl
      rw [hfk2] at h
      -- `fib (2*(k'+1)) = (fib(k'+1) + fib k') * fib(k'+1) + fib(k'+1) * fib k'`
      -- Add `fib(k'+1)^2`: equals `2 * fib(k'+1) * (fib(k'+1) + fib k') = 2 * fib(k'+1) * fib(k'+2)`!
      rw [Nat.add_mul] at h
      have hfk2' : fib (k' + 1 + 1) = fib (k' + 1) + fib k' := rfl
      rw [hfk2', Nat.mul_add (2 * fib (k' + 1))]
      have h1 : 2 * fib (k' + 1) * fib (k' + 1) = 2 * (fib (k' + 1) * fib (k' + 1)) := Nat.mul_assoc _ _ _
      have h2 : 2 * fib (k' + 1) * fib k' = 2 * (fib (k' + 1) * fib k') := Nat.mul_assoc _ _ _
      have hcomm : fib k' * fib (k' + 1) = fib (k' + 1) * fib k' := Nat.mul_comm _ _
      rw [h1, h2]
      omega

private theorem fibMod_ref_go_inv (m k i : Nat) :
    fibMod_ref.go m k (fib i % m) (fib (i + 1) % m) = fib (i + k) % m := by
  induction k generalizing i with
  | zero => simp [fibMod_ref.go]
  | succ k ih =>
      simp only [fibMod_ref.go, Nat.mod_mod_of_dvd _ (Nat.dvd_refl m)]
      have hsum : (fib i % m + fib (i + 1) % m) % m = fib (i + 2) % m := by
        rw [← Nat.add_mod]
        have hf : fib (i + 2) = fib (i + 1) + fib i := rfl
        rw [hf, Nat.add_comm]
      rw [hsum]
      have := ih (i + 1)
      have hidx : i + 1 + k = i + (k + 1) := by omega
      rw [hidx] at this
      exact this

theorem fibMod_ref_eq_fib (n m : Nat) : fibMod_ref n m = fib n % m := by
  simpa [fibMod_ref, fib] using fibMod_ref_go_inv m n 0

private theorem fibPairMod_opt_spec (n m : Nat) :
    fibPairMod_opt n m = (fib n % m, fib (n + 1) % m) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold fibPairMod_opt
      split
      · rename_i h0
        subst h0; simp [fib]
      · rename_i hne
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
        rw [ih (n / 2) hlt]
        dsimp only
        let k := n / 2
        have hc : (fib k % m * (2 * (fib (k + 1) % m) + m - fib k % m)) % m = fib (2 * k) % m := by
          cases m with
          | zero =>
              simp only [Nat.mod_zero, Nat.add_zero]
              have h2 := fib_two_mul k
              have hle : fib k ≤ 2 * fib (k + 1) := by
                have hmono : fib k ≤ fib (k + 1) := by
                  cases k with
                  | zero => simp [fib]
                  | succ k' => simp [fib]
                omega
              have hmul : fib k * (2 * fib (k + 1) - fib k) + fib k * fib k = 2 * fib k * fib (k + 1) := by
                rw [Nat.mul_sub, Nat.sub_add_cancel (Nat.mul_le_mul_left _ hle), Nat.mul_left_comm, Nat.mul_assoc]
              omega
          | succ m' =>
              have hM : 0 < m' + 1 := Nat.succ_pos m'
              have ha_lt : fib k % (m' + 1) < m' + 1 := Nat.mod_lt _ hM
              have hle : fib k % (m' + 1) ≤ 2 * (fib (k + 1) % (m' + 1)) + (m' + 1) := by omega
              have hadd : (fib k % (m' + 1) * (2 * (fib (k + 1) % (m' + 1)) + (m' + 1) - fib k % (m' + 1)) +
                    fib k % (m' + 1) * (fib k % (m' + 1))) % (m' + 1) =
                  (fib (2 * k) + fib k * fib k) % (m' + 1) := by
                have hsimp : fib k % (m' + 1) * (2 * (fib (k + 1) % (m' + 1)) + (m' + 1) - fib k % (m' + 1)) +
                      fib k % (m' + 1) * (fib k % (m' + 1)) =
                    fib k % (m' + 1) * (2 * (fib (k + 1) % (m' + 1)) + (m' + 1)) := by
                  rw [← Nat.mul_add, Nat.sub_add_cancel hle]
                rw [hsimp, Nat.mul_add, Nat.add_mul_mod_self_right, fib_two_mul k]
                rw [Nat.mul_left_comm (fib k % (m' + 1)) 2, ← Nat.mul_assoc]
                rw [Nat.mul_mod (2 * (fib k % (m' + 1))), Nat.mul_mod 2 (fib k % (m' + 1)),
                    Nat.mod_mod_of_dvd _ (Nat.dvd_refl (m' + 1)), Nat.mod_mod_of_dvd _ (Nat.dvd_refl (m' + 1))]
                rw [← Nat.mul_mod 2 (fib k), ← Nat.mul_mod (2 * fib k)]
              have haa : (fib k % (m' + 1) * (fib k % (m' + 1))) % (m' + 1) = (fib k * fib k) % (m' + 1) := by
                rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl (m' + 1)), ← Nat.mul_mod]
              have h1 := Nat.add_mod (fib k % (m' + 1) * (2 * (fib (k + 1) % (m' + 1)) + (m' + 1) - fib k % (m' + 1)))
                (fib k % (m' + 1) * (fib k % (m' + 1))) (m' + 1)
              have h2 := Nat.add_mod (fib (2 * k)) (fib k * fib k) (m' + 1)
              rw [haa] at h1
              have hmod_eq : ((fib k % (m' + 1) * (2 * (fib (k + 1) % (m' + 1)) + (m' + 1) - fib k % (m' + 1))) % (m' + 1) +
                    (fib k * fib k) % (m' + 1)) % (m' + 1) =
                  (fib (2 * k) % (m' + 1) + (fib k * fib k) % (m' + 1)) % (m' + 1) := by
                rw [← h1, ← h2]; exact hadd
              have hlt1 : (fib k % (m' + 1) * (2 * (fib (k + 1) % (m' + 1)) + (m' + 1) - fib k % (m' + 1))) % (m' + 1) < m' + 1 :=
                Nat.mod_lt _ hM
              have hlt2 : fib (2 * k) % (m' + 1) < m' + 1 := Nat.mod_lt _ hM
              have hlt3 : (fib k * fib k) % (m' + 1) < m' + 1 := Nat.mod_lt _ hM
              have hcancel : ∀ (A B C M : Nat), A < M → B < M → C < M → (A + C) % M = (B + C) % M → A = B := by
                intro A B C M hA hB hC hEq
                by_cases h1 : A + C < M <;> by_cases h2 : B + C < M
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hEq; omega
                · have h2' : (B + C) % M = B + C - M := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [Nat.mod_eq_of_lt h1, h2'] at hEq; omega
                · have h1' : (A + C) % M = A + C - M := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [h1', Nat.mod_eq_of_lt h2] at hEq; omega
                · have h1' : (A + C) % M = A + C - M := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  have h2' : (B + C) % M = B + C - M := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [h1', h2'] at hEq; omega
              exact hcancel _ _ _ _ hlt1 hlt2 hlt3 hmod_eq
        have hd : (fib k % m * (fib k % m) + fib (k + 1) % m * (fib (k + 1) % m)) % m = fib (2 * k + 1) % m := by
          rw [fib_two_mul_succ k, Nat.add_mod]
          rw [Nat.mul_mod (fib k % m), Nat.mod_mod_of_dvd _ (Nat.dvd_refl m), ← Nat.mul_mod]
          rw [Nat.mul_mod (fib (k + 1) % m), Nat.mod_mod_of_dvd _ (Nat.dvd_refl m), ← Nat.mul_mod]
          rw [← Nat.add_mod]
        split
        · rename_i heven
          have hn : 2 * k = n := by omega
          rw [hc, hd, hn]
        · rename_i hodd
          have hn1 : 2 * k + 1 = n := by omega
          have hn2 : 2 * k + 2 = n + 1 := by omega
          rw [hc, hd, hn1]
          have hsum : (fib (2 * k) % m + fib n % m) % m = fib (n + 1) % m := by
            rw [← Nat.add_mod, ← hn1]
            have hf : fib (2 * k + 1 + 1) = fib (2 * k + 1) + fib (2 * k) := rfl
            rw [hf, Nat.add_comm]
          rw [hsum]

/-! ## Headline Universal Theorem -/

theorem fibMod_opt_equiv (n m : Nat) : fibMod_opt n m = fibMod_ref n m := by
  rw [fibMod_opt, fibPairMod_opt_spec, fibMod_ref_eq_fib]

end VeriCKernels.FastFibMod

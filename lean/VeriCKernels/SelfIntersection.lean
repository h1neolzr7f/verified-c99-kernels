/-!
# VeriCKernels.SelfIntersection — Universally Verified Sweep-Line Segment Self-Intersection Counter

Directly motivated by our `geovec-math-flow` project (`src/geovec/curvature_flow.py:count_self_intersections`),
replacing an $O(M^2)$ nested Python/PyTorch scalar loop with a formally verified $O(M \log M + K)$
X-sorted sweep-line + AABB separating-axis kernel.

Proves universally over ALL exact 2D integer segments (zero `sorry`, zero `native_decide`,
standard Lean axioms only):
1. `aabb_disjoint_no_proper_intersect`: Exact Separating-Axis Theorem via the cross-weighted
   intersection polynomial identity `d2*q1x - d1*q2x = d3*p2x - d4*p1x` (and symmetrically in `y`).
2. `sweep_early_break_equiv`: For any list of segments sorted ascending by `minX`, stopping the
   inner scan at the first segment `s'` with `s.maxX < s'.minX` computes the EXACT same count
   as scanning all remaining segments!
3. `countPairs_sweep_equiv`: Full universal equivalence of the X-sorted sweep-line counter
   against the brute-force $O(M^2)$ pair counter on every sorted segment list.
-/

namespace VeriCKernels.SelfIntersection

structure Seg where
  id : Nat
  x1 : Int
  y1 : Int
  x2 : Int
  y2 : Int
  deriving Repr, BEq, DecidableEq

@[inline] def Seg.minX (s : Seg) : Int := min s.x1 s.x2
@[inline] def Seg.maxX (s : Seg) : Int := max s.x1 s.x2
@[inline] def Seg.minY (s : Seg) : Int := min s.y1 s.y2
@[inline] def Seg.maxY (s : Seg) : Int := max s.y1 s.y2

/-- Exact 2D orientation determinant matching `geovec/curvature_flow.py:_ccw`. -/
@[inline] def ccw (ax ay bx by_ cx cy : Int) : Int :=
  (cy - ay) * (bx - ax) - (by_ - ay) * (cx - ax)

/-- Exact strict segment intersection test matching `geovec/curvature_flow.py:154-158`. -/
@[inline] def properIntersect (p q : Seg) : Bool :=
  let d1 := ccw p.x1 p.y1 p.x2 p.y2 q.x1 q.y1
  let d2 := ccw p.x1 p.y1 p.x2 p.y2 q.x2 q.y2
  let d3 := ccw q.x1 q.y1 q.x2 q.y2 p.x1 p.y1
  let d4 := ccw q.x1 q.y1 q.x2 q.y2 p.x2 p.y2
  decide (d1 * d2 < 0 ∧ d3 * d4 < 0)

/-- Non-adjacent check for an `M`-segment closed or open polyline. -/
@[inline] def isNonAdjacent (M : Nat) (closed : Bool) (i j : Nat) : Bool :=
  let diff := if i ≤ j then j - i else i - j
  if diff ≤ 1 then false
  else if closed && diff + 1 == M then false
  else true

/-- Reference single-pair contribution (unconditional `ccw` check). -/
@[inline] def pairHitRef (M : Nat) (closed : Bool) (p q : Seg) : Nat :=
  if isNonAdjacent M closed p.id q.id && properIntersect p q then 1 else 0

/-- Optimized single-pair contribution (AABB separating-axis guard before `ccw`). -/
@[inline] def pairHitOpt (M : Nat) (closed : Bool) (p q : Seg) : Nat :=
  if p.maxX < q.minX || q.maxX < p.minX || p.maxY < q.minY || q.maxY < p.minY then 0
  else if isNonAdjacent M closed p.id q.id && properIntersect p q then 1 else 0

/-! ## Separating-Axis Theorem via Cross-Weighted Intersection Polynomial Identity -/

private theorem cross_identities (p q : Seg) :
    let d1 := ccw p.x1 p.y1 p.x2 p.y2 q.x1 q.y1
    let d2 := ccw p.x1 p.y1 p.x2 p.y2 q.x2 q.y2
    let d3 := ccw q.x1 q.y1 q.x2 q.y2 p.x1 p.y1
    let d4 := ccw q.x1 q.y1 q.x2 q.y2 p.x2 p.y2
    (d2 - d1 = d3 - d4) ∧
    (d2 * q.x1 - d1 * q.x2 = d3 * p.x2 - d4 * p.x1) ∧
    (d2 * q.y1 - d1 * q.y2 = d3 * p.y2 - d4 * p.y1) := by
  dsimp only [ccw]
  refine ⟨by grind, by grind, by grind⟩

private theorem mul_neg_cases {a b : Int} (h : a * b < 0) :
    (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0) := by
  by_cases ha : a < 0
  · by_cases hb : 0 < b
    · exact Or.inl ⟨ha, hb⟩
    · have : 0 ≤ a * b := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      omega
  · by_cases ha0 : a = 0
    · subst ha0; simp at h
    · have hapos : 0 < a := by omega
      by_cases hb : b < 0
      · exact Or.inr ⟨hapos, hb⟩
      · have : 0 ≤ a * b := Int.mul_nonneg (by omega) (by omega)
        omega

private theorem sep_axis_1d {d1 d2 d3 d4 u1 u2 v1 v2 : Int}
    (h12 : d1 * d2 < 0)
    (h34 : d3 * d4 < 0)
    (hD : d2 - d1 = d3 - d4)
    (hX : d2 * v1 - d1 * v2 = d3 * u2 - d4 * u1) :
    max u1 u2 ≥ min v1 v2 ∧ max v1 v2 ≥ min u1 u2 := by
  rcases mul_neg_cases h12 with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · -- Case `d1 < 0 < d2`, so `D = d2 - d1 = d3 - d4 > 0`, forcing `d4 < 0 < d3`
    have hDpos : 0 < d2 - d1 := by omega
    have ⟨hd4, hd3⟩ : d4 < 0 ∧ 0 < d3 := by
      rcases mul_neg_cases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · omega
      · exact ⟨h4, h3⟩
    have hlo_v : (d2 - d1) * min v1 v2 ≤ d2 * v1 - d1 * v2 := by
      have t1 : d2 * min v1 v2 ≤ d2 * v1 := Int.mul_le_mul_of_nonneg_left (Int.min_le_left v1 v2) (by omega)
      have t2 : (-d1) * min v1 v2 ≤ (-d1) * v2 := Int.mul_le_mul_of_nonneg_left (Int.min_le_right v1 v2) (by omega)
      have hid : (d2 - d1) * min v1 v2 = d2 * min v1 v2 + (-d1) * min v1 v2 := by grind
      have hid2 : d2 * v1 - d1 * v2 = d2 * v1 + (-d1) * v2 := by grind
      omega
    have hhi_u : d3 * u2 - d4 * u1 ≤ (d3 - d4) * max u1 u2 := by
      have t1 : d3 * u2 ≤ d3 * max u1 u2 := Int.mul_le_mul_of_nonneg_left (Int.le_max_right u1 u2) (by omega)
      have t2 : (-d4) * u1 ≤ (-d4) * max u1 u2 := Int.mul_le_mul_of_nonneg_left (Int.le_max_left u1 u2) (by omega)
      have hid : (d3 - d4) * max u1 u2 = d3 * max u1 u2 + (-d4) * max u1 u2 := by grind
      have hid2 : d3 * u2 - d4 * u1 = d3 * u2 + (-d4) * u1 := by grind
      omega
    have hlo_u : (d3 - d4) * min u1 u2 ≤ d3 * u2 - d4 * u1 := by
      have t1 : d3 * min u1 u2 ≤ d3 * u2 := Int.mul_le_mul_of_nonneg_left (Int.min_le_right u1 u2) (by omega)
      have t2 : (-d4) * min u1 u2 ≤ (-d4) * u1 := Int.mul_le_mul_of_nonneg_left (Int.min_le_left u1 u2) (by omega)
      have hid : (d3 - d4) * min u1 u2 = d3 * min u1 u2 + (-d4) * min u1 u2 := by grind
      have hid2 : d3 * u2 - d4 * u1 = d3 * u2 + (-d4) * u1 := by grind
      omega
    have hhi_v : d2 * v1 - d1 * v2 ≤ (d2 - d1) * max v1 v2 := by
      have t1 : d2 * v1 ≤ d2 * max v1 v2 := Int.mul_le_mul_of_nonneg_left (Int.le_max_left v1 v2) (by omega)
      have t2 : (-d1) * v2 ≤ (-d1) * max v1 v2 := Int.mul_le_mul_of_nonneg_left (Int.le_max_right v1 v2) (by omega)
      have hid : (d2 - d1) * max v1 v2 = d2 * max v1 v2 + (-d1) * max v1 v2 := by grind
      have hid2 : d2 * v1 - d1 * v2 = d2 * v1 + (-d1) * v2 := by grind
      omega
    have h1 : (d2 - d1) * min v1 v2 ≤ (d2 - d1) * max u1 u2 := by
      rw [← hD] at hhi_u; omega
    have h2 : (d2 - d1) * min u1 u2 ≤ (d2 - d1) * max v1 v2 := by
      rw [← hD] at hlo_u; omega
    constructor
    · exact Int.le_of_mul_le_mul_left h1 hDpos
    · exact Int.le_of_mul_le_mul_left h2 hDpos
  · -- Case `d2 < 0 < d1`, so `d1 - d2 = d4 - d3 > 0`, forcing `d3 < 0 < d4`
    have hDpos : 0 < d1 - d2 := by omega
    have ⟨hd3, hd4⟩ : d3 < 0 ∧ 0 < d4 := by
      rcases mul_neg_cases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨h3, h4⟩
      · omega
    have hX' : d1 * v2 - d2 * v1 = d4 * u1 - d3 * u2 := by omega
    have hD' : d1 - d2 = d4 - d3 := by omega
    have hlo_v : (d1 - d2) * min v1 v2 ≤ d1 * v2 - d2 * v1 := by
      have t1 : d1 * min v1 v2 ≤ d1 * v2 := Int.mul_le_mul_of_nonneg_left (Int.min_le_right v1 v2) (by omega)
      have t2 : (-d2) * min v1 v2 ≤ (-d2) * v1 := Int.mul_le_mul_of_nonneg_left (Int.min_le_left v1 v2) (by omega)
      have hid : (d1 - d2) * min v1 v2 = d1 * min v1 v2 + (-d2) * min v1 v2 := by grind
      have hid2 : d1 * v2 - d2 * v1 = d1 * v2 + (-d2) * v1 := by grind
      omega
    have hhi_u : d4 * u1 - d3 * u2 ≤ (d4 - d3) * max u1 u2 := by
      have t1 : d4 * u1 ≤ d4 * max u1 u2 := Int.mul_le_mul_of_nonneg_left (Int.le_max_left u1 u2) (by omega)
      have t2 : (-d3) * u2 ≤ (-d3) * max u1 u2 := Int.mul_le_mul_of_nonneg_left (Int.le_max_right u1 u2) (by omega)
      have hid : (d4 - d3) * max u1 u2 = d4 * max u1 u2 + (-d3) * max u1 u2 := by grind
      have hid2 : d4 * u1 - d3 * u2 = d4 * u1 + (-d3) * u2 := by grind
      omega
    have hlo_u : (d4 - d3) * min u1 u2 ≤ d4 * u1 - d3 * u2 := by
      have t1 : d4 * min u1 u2 ≤ d4 * u1 := Int.mul_le_mul_of_nonneg_left (Int.min_le_left u1 u2) (by omega)
      have t2 : (-d3) * min u1 u2 ≤ (-d3) * u2 := Int.mul_le_mul_of_nonneg_left (Int.min_le_right u1 u2) (by omega)
      have hid : (d4 - d3) * min u1 u2 = d4 * min u1 u2 + (-d3) * min u1 u2 := by grind
      have hid2 : d4 * u1 - d3 * u2 = d4 * u1 + (-d3) * u2 := by grind
      omega
    have hhi_v : d1 * v2 - d2 * v1 ≤ (d1 - d2) * max v1 v2 := by
      have t1 : d1 * v2 ≤ d1 * max v1 v2 := Int.mul_le_mul_of_nonneg_left (Int.le_max_right v1 v2) (by omega)
      have t2 : (-d2) * v1 ≤ (-d2) * max v1 v2 := Int.mul_le_mul_of_nonneg_left (Int.le_max_left v1 v2) (by omega)
      have hid : (d1 - d2) * max v1 v2 = d1 * max v1 v2 + (-d2) * max v1 v2 := by grind
      have hid2 : d1 * v2 - d2 * v1 = d1 * v2 + (-d2) * v1 := by grind
      omega
    have h1 : (d1 - d2) * min v1 v2 ≤ (d1 - d2) * max u1 u2 := by
      rw [← hD'] at hhi_u; omega
    have h2 : (d1 - d2) * min u1 u2 ≤ (d1 - d2) * max v1 v2 := by
      rw [← hD'] at hlo_u; omega
    constructor
    · exact Int.le_of_mul_le_mul_left h1 hDpos
    · exact Int.le_of_mul_le_mul_left h2 hDpos

/-! ## Headline Theorem 1: Separating-Axis Theorem (AABB Disjoint ⇒ Zero Proper Intersection) -/

theorem aabb_disjoint_no_proper_intersect (p q : Seg)
    (hdisj : p.maxX < q.minX ∨ q.maxX < p.minX ∨ p.maxY < q.minY ∨ q.maxY < p.minY) :
    properIntersect p q = false := by
  dsimp only [properIntersect]
  cases h : decide (ccw p.x1 p.y1 p.x2 p.y2 q.x1 q.y1 * ccw p.x1 p.y1 p.x2 p.y2 q.x2 q.y2 < 0 ∧
                    ccw q.x1 q.y1 q.x2 q.y2 p.x1 p.y1 * ccw q.x1 q.y1 q.x2 q.y2 p.x2 p.y2 < 0)
  · rfl
  · exfalso
    have ⟨h12, h34⟩ := of_decide_eq_true h
    have ⟨hD, hX, hY⟩ := cross_identities p q
    have ⟨hx1, hx2⟩ := sep_axis_1d h12 h34 hD hX
    have ⟨hy1, hy2⟩ := sep_axis_1d h12 h34 hD hY
    dsimp only [Seg.minX, Seg.maxX, Seg.minY, Seg.maxY] at hdisj
    omega

theorem pairHitOpt_equiv (M : Nat) (closed : Bool) (p q : Seg) :
    pairHitOpt M closed p q = pairHitRef M closed p q := by
  dsimp only [pairHitOpt, pairHitRef]
  split
  · rename_i hcond
    have hdisj : p.maxX < q.minX ∨ q.maxX < p.minX ∨ p.maxY < q.minY ∨ q.maxY < p.minY := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ((h1 | h2) | h3) | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    rw [aabb_disjoint_no_proper_intersect p q hdisj]
    simp
  · rfl

/-! ## Headline Theorem 2 & 3: X-Sorted Sweep-Line Early-Break Equivalence -/

/-- Sortedness predicate: segments ordered non-decreasingly by `minX`. -/
def SortedByMinX : List Seg → Prop
  | []           => True
  | [_]          => True
  | a :: b :: rs => a.minX ≤ b.minX ∧ SortedByMinX (b :: rs)

private theorem sorted_forall_le {a : Seg} {rs : List Seg}
    (hs : SortedByMinX (a :: rs)) : ∀ q ∈ rs, a.minX ≤ q.minX := by
  induction rs generalizing a with
  | nil => intro _ hm; cases hm
  | cons b tail ih =>
      obtain ⟨hab, htail⟩ := hs
      intro q hm
      cases hm with
      | head => exact hab
      | tail _ hmem =>
          have hbq := ih htail q hmem
          omega

/-- Reference inner loop: scan ALL remaining segments unconditionally. -/
def scanAgainstRef (M : Nat) (closed : Bool) (p : Seg) : List Seg → Nat
  | []      => 0
  | q :: qs => pairHitRef M closed p q + scanAgainstRef M closed p qs

/-- Evolved sweep-line inner loop: BREAK immediately at the first `q` with `p.maxX < q.minX`! -/
def scanAgainstSweep (M : Nat) (closed : Bool) (p : Seg) : List Seg → Nat
  | []      => 0
  | q :: qs =>
      if p.maxX < q.minX then 0
      else pairHitOpt M closed p q + scanAgainstSweep M closed p qs

theorem scanAgainstSweep_equiv (M : Nat) (closed : Bool) (p : Seg) (qs : List Seg)
    (hsorted : SortedByMinX qs) :
    scanAgainstSweep M closed p qs = scanAgainstRef M closed p qs := by
  induction qs with
  | nil => rfl
  | cons q tail ih =>
      dsimp only [scanAgainstSweep, scanAgainstRef]
      split
      · rename_i hlt
        -- Early break! Prove EVERY remaining segment in `q :: tail` has `p.maxX < r.minX` → 0 hits!
        have hq0 : pairHitRef M closed p q = 0 := by
          rw [← pairHitOpt_equiv]
          dsimp [pairHitOpt]
          have hb : decide (p.maxX < q.minX) = true := decide_eq_true hlt
          simp [hb]
        have htail0 : ∀ l : List Seg, (∀ r ∈ l, p.maxX < r.minX) → scanAgainstRef M closed p l = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons r rs ihr =>
              dsimp only [scanAgainstRef]
              have hr : p.maxX < r.minX := hl r (List.mem_cons_self ..)
              have hr0 : pairHitRef M closed p r = 0 := by
                rw [← pairHitOpt_equiv]
                dsimp [pairHitOpt]
                have hb : decide (p.maxX < r.minX) = true := decide_eq_true hr
                simp [hb]
              rw [hr0, ihr (fun x hx => hl x (List.mem_cons_of_mem r hx))]
        have hfor := sorted_forall_le hsorted
        have hall : ∀ r ∈ tail, p.maxX < r.minX := fun r hr => by have := hfor r hr; omega
        rw [hq0, htail0 tail hall]
      · have htail_sorted : SortedByMinX tail := by
          cases tail with
          | nil => trivial
          | cons _ _ => exact hsorted.2
        rw [pairHitOpt_equiv, ih htail_sorted]

/-- Reference brute-force $O(M^2)$ total pair counter. -/
def countPairsRef (M : Nat) (closed : Bool) : List Seg → Nat
  | []      => 0
  | p :: ps => scanAgainstRef M closed p ps + countPairsRef M closed ps

/-- Evolved X-sorted sweep-line counter ($O(M \log M + K)$ with early break!). -/
def countPairsSweep (M : Nat) (closed : Bool) : List Seg → Nat
  | []      => 0
  | p :: ps => scanAgainstSweep M closed p ps + countPairsSweep M closed ps

theorem countPairsSweep_equiv (M : Nat) (closed : Bool) (segs : List Seg)
    (hsorted : SortedByMinX segs) :
    countPairsSweep M closed segs = countPairsRef M closed segs := by
  induction segs with
  | nil => rfl
  | cons p ps ih =>
      have hps : SortedByMinX ps := by
        cases ps with
        | nil => trivial
        | cons _ _ => exact hsorted.2
      dsimp only [countPairsSweep, countPairsRef]
      rw [scanAgainstSweep_equiv M closed p ps hps, ih hps]

end VeriCKernels.SelfIntersection

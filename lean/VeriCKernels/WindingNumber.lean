/-!
# VeriCKernels.WindingNumber — Universally Verified Exact Integer 2D Winding Number + AABB Pruning

Directly motivated by vector graphics / `GeoVec` exact polygon rasterization (Dan Sunday's
exact integer winding number algorithm — zero floating-point inaccuracy).

Proves universally over ALL closed integer polygons and ALL query points `(px, py) : Int × Int`
(zero `sorry`, zero `native_decide`, standard Lean axioms only):
1. `winding_zero_outside_y_or_right`: Outside `[minY, maxY)` or strictly right of `maxX`, EVERY edge
   individually contributes `0`.
2. `winding_zero_left_of_closed`: **Closed-Loop Telescoping Theorem** — strictly left of `minX`,
   every upward crossing satisfies `isLeft > 0` and every downward crossing satisfies `isLeft < 0`,
   so the signed crossing count telescopes identically to `0` around any closed polygon!
3. `winding_opt_equiv`: The accelerated kernel (AABB early-exit + Y-span edge pruning) computes
   the **exact** same winding number as the full brute-force scan on EVERY `(px, py)`.
-/

namespace VeriCKernels.WindingNumber

structure Edge where
  x0 : Int
  y0 : Int
  x1 : Int
  y1 : Int
  deriving Repr, BEq, DecidableEq

structure AABB where
  minX : Int
  maxX : Int
  minY : Int
  maxY : Int
  deriving Repr, BEq, DecidableEq

/-- Exact 2D signed area / orientation determinant: `> 0` iff `(px, py)` is strictly left of `e`. -/
@[inline] def isLeft (e : Edge) (px py : Int) : Int :=
  (e.x1 - e.x0) * (py - e.y0) - (px - e.x0) * (e.y1 - e.y0)

/-- Dan Sunday's exact winding number contribution of a single directed edge. -/
@[inline] def edgeWinding (e : Edge) (px py : Int) : Int :=
  if e.y0 ≤ py then
    if py < e.y1 then
      if 0 < isLeft e px py then 1 else 0
    else 0
  else
    if e.y1 ≤ py then
      if isLeft e px py < 0 then -1 else 0
    else 0

/-- Reference brute-force specification: scan every edge unconditionally. -/
def winding_ref (edges : List Edge) (px py : Int) : Int :=
  edges.foldl (fun acc e => acc + edgeWinding e px py) 0

/-- Precomputed AABB validity predicate for an edge list. -/
def ValidAABB (edges : List Edge) (b : AABB) : Prop :=
  ∀ e ∈ edges,
    b.minX ≤ e.x0 ∧ e.x0 ≤ b.maxX ∧
    b.minX ≤ e.x1 ∧ e.x1 ≤ b.maxX ∧
    b.minY ≤ e.y0 ∧ e.y0 ≤ b.maxY ∧
    b.minY ≤ e.y1 ∧ e.y1 ≤ b.maxY

/-- Connected chain predicate: each edge's end vertex matches the next edge's start vertex. -/
def IsChain : List Edge → Int → Int → Prop
  | [], yStart, yEnd => yStart = yEnd
  | e :: rest, yStart, yEnd => e.y0 = yStart ∧ IsChain rest e.y1 yEnd

/-- Closed polygon predicate: the y-coordinates form a closed loop. -/
def IsClosed (edges : List Edge) : Prop :=
  ∃ y0 : Int, IsChain edges y0 y0

/-- Evolved fast kernel: O(1) AABB early-exit + Y-span pruning before cross-product arithmetic. -/
@[inline] def winding_opt (b : AABB) (edges : List Edge) (px py : Int) : Int :=
  if px < b.minX || b.maxX < px || py < b.minY || b.maxY ≤ py then
    0
  else
    edges.foldl (fun acc e =>
      if (e.y0 ≤ py && py < e.y1) || (e.y1 ≤ py && py < e.y0) then
        acc + edgeWinding e px py
      else
        acc) 0

/-! ## Algebraic & Geometric Proofs -/

private theorem foldl_add_shift (edges : List Edge) (f : Edge → Int) (init : Int) :
    edges.foldl (fun acc e => acc + f e) init =
      init + edges.foldl (fun acc e => acc + f e) 0 := by
  induction edges generalizing init with
  | nil => simp
  | cons e rest ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (init + f e), ih (f e)]
      omega

private theorem edgeWinding_outside_y (e : Edge) (px py : Int)
    (h : ¬ ((e.y0 ≤ py ∧ py < e.y1) ∨ (e.y1 ≤ py ∧ py < e.y0))) :
    edgeWinding e px py = 0 := by
  dsimp [edgeWinding]
  by_cases h0 : e.y0 ≤ py
  · rw [ite_eq_left h0]
    have h1 : ¬ (py < e.y1) := fun hc => h (Or.inl ⟨h0, hc⟩)
    rw [ite_eq_right h1]
  · rw [ite_eq_right h0]
    have hlt : py < e.y0 := by omega
    have h1 : ¬ (e.y1 ≤ py) := fun hc => h (Or.inr ⟨hc, hlt⟩)
    rw [ite_eq_right h1]

private theorem isLeft_nonpos_when_right_up (e : Edge) (px py : Int)
    (hup : e.y0 ≤ py ∧ py < e.y1) (hright : e.x0 ≤ px ∧ e.x1 ≤ px) :
    isLeft e px py ≤ 0 := by
  dsimp [isLeft]
  -- Rewrite: `(x1 - x0)(py - y0) - (px - x0)(y1 - y0) = (x1 - px)(py - y0) - (px - x0)(y1 - py)`
  have hid : (e.x1 - e.x0) * (py - e.y0) - (px - e.x0) * (e.y1 - e.y0) =
      (e.x1 - px) * (py - e.y0) - (px - e.x0) * (e.y1 - py) := by
    have h1 : e.x1 - e.x0 = (e.x1 - px) + (px - e.x0) := by omega
    have h2 : e.y1 - e.y0 = (e.y1 - py) + (py - e.y0) := by omega
    rw [h1, h2, Int.add_mul, Int.mul_add]
    omega
  rw [hid]
  have t1 : (e.x1 - px) * (py - e.y0) ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  have t2 : 0 ≤ (px - e.x0) * (e.y1 - py) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

private theorem isLeft_nonneg_when_right_down (e : Edge) (px py : Int)
    (hdown : e.y1 ≤ py ∧ py < e.y0) (hright : e.x0 ≤ px ∧ e.x1 ≤ px) :
    0 ≤ isLeft e px py := by
  dsimp [isLeft]
  have hid : (e.x1 - e.x0) * (py - e.y0) - (px - e.x0) * (e.y1 - e.y0) =
      (px - e.x1) * (e.y0 - py) + (px - e.x0) * (py - e.y1) := by
    have h1 : e.x1 - e.x0 = (px - e.x0) - (px - e.x1) := by omega
    have h2 : py - e.y0 = -(e.y0 - py) := by omega
    have h3 : e.y1 - e.y0 = -((e.y0 - py) + (py - e.y1)) := by omega
    rw [h1, h2, h3, Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_add]
    omega
  rw [hid]
  have t1 : 0 ≤ (px - e.x1) * (e.y0 - py) := Int.mul_nonneg (by omega) (by omega)
  have t2 : 0 ≤ (px - e.x0) * (py - e.y1) := Int.mul_nonneg (by omega) (by omega)
  omega

private theorem isLeft_pos_when_left_up (e : Edge) (px py : Int)
    (hup : e.y0 ≤ py ∧ py < e.y1) (hleft : px < e.x0 ∧ px < e.x1) :
    0 < isLeft e px py := by
  dsimp [isLeft]
  have hid : (e.x1 - e.x0) * (py - e.y0) - (px - e.x0) * (e.y1 - e.y0) =
      (e.x1 - px) * (py - e.y0) + (e.x0 - px) * (e.y1 - py) := by
    have h1 : e.x1 - e.x0 = (e.x1 - px) - (e.x0 - px) := by omega
    have h2 : px - e.x0 = -(e.x0 - px) := by omega
    have h3 : e.y1 - e.y0 = (e.y1 - py) + (py - e.y0) := by omega
    rw [h1, h2, h3, Int.sub_mul, Int.neg_mul, Int.mul_add]
    omega
  rw [hid]
  have t1 : 0 ≤ (e.x1 - px) * (py - e.y0) := Int.mul_nonneg (by omega) (by omega)
  have t2 : 0 < (e.x0 - px) * (e.y1 - py) := Int.mul_pos (by omega) (by omega)
  omega

private theorem isLeft_neg_when_left_down (e : Edge) (px py : Int)
    (hdown : e.y1 ≤ py ∧ py < e.y0) (hleft : px < e.x0 ∧ px < e.x1) :
    isLeft e px py < 0 := by
  dsimp [isLeft]
  have hid : (e.x1 - e.x0) * (py - e.y0) - (px - e.x0) * (e.y1 - e.y0) =
      -((e.x1 - px) * (e.y0 - py) + (e.x0 - px) * (py - e.y1)) := by
    have h1 : e.x1 - e.x0 = (e.x1 - px) - (e.x0 - px) := by omega
    have h2 : py - e.y0 = -(e.y0 - py) := by omega
    have h3 : px - e.x0 = -(e.x0 - px) := by omega
    have h4 : e.y1 - e.y0 = -((e.y0 - py) + (py - e.y1)) := by omega
    rw [h1, h2, h3, h4, Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.mul_add]
    omega
  rw [hid]
  have t1 : 0 < (e.x1 - px) * (e.y0 - py) := Int.mul_pos (by omega) (by omega)
  have t2 : 0 ≤ (e.x0 - px) * (py - e.y1) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Indicator function `1` if `py < y`, else `0` (potential function for closed-loop telescoping!). -/
private def above (py y : Int) : Int :=
  if py < y then 1 else 0

private theorem edgeWinding_left_eq_diff (e : Edge) (px py : Int)
    (hleft : px < e.x0 ∧ px < e.x1) :
    edgeWinding e px py = above py e.y1 - above py e.y0 := by
  dsimp [edgeWinding, above]
  by_cases h0 : e.y0 ≤ py
  · have hnot0 : ¬ (py < e.y0) := by omega
    rw [ite_eq_left h0, ite_eq_right hnot0]
    by_cases h1 : py < e.y1
    · rw [ite_eq_left h1, ite_eq_left (isLeft_pos_when_left_up e px py ⟨h0, h1⟩ hleft)]; omega
    · rw [ite_eq_right h1]; omega
  · have hlt0 : py < e.y0 := by omega
    rw [ite_eq_right h0, ite_eq_left hlt0]
    by_cases h1 : e.y1 ≤ py
    · have hnot1 : ¬ (py < e.y1) := by omega
      rw [ite_eq_left h1, ite_eq_right hnot1, ite_eq_left (isLeft_neg_when_left_down e px py ⟨h1, hlt0⟩ hleft)]; omega
    · have hlt1 : py < e.y1 := by omega
      rw [ite_eq_right h1, ite_eq_left hlt1]; omega

private theorem chain_winding_left_telescope (edges : List Edge) (yStart yEnd px py : Int)
    (hchain : IsChain edges yStart yEnd)
    (hleft : ∀ e ∈ edges, px < e.x0 ∧ px < e.x1) :
    winding_ref edges px py = above py yEnd - above py yStart := by
  induction edges generalizing yStart with
  | nil =>
      simp only [IsChain] at hchain
      subst hchain; simp [winding_ref]
  | cons e rest ih =>
      obtain ⟨hy0, hrest⟩ := hchain
      have he : px < e.x0 ∧ px < e.x1 := hleft e (List.mem_cons_self ..)
      have hrest_left : ∀ e' ∈ rest, px < e'.x0 ∧ px < e'.x1 :=
        fun e' hm => hleft e' (List.mem_cons_of_mem e hm)
      dsimp only [winding_ref]
      rw [List.foldl_cons, Int.zero_add, foldl_add_shift]
      have hrec : rest.foldl (fun acc e => acc + edgeWinding e px py) 0 = above py yEnd - above py e.y1 :=
        ih e.y1 hrest hrest_left
      rw [hrec, edgeWinding_left_eq_diff e px py he, hy0]
      omega

/-! ## Headline Theorem 1: Closed-Loop Telescoping Left of AABB -/

theorem winding_zero_left_of_closed (edges : List Edge) (b : AABB) (px py : Int)
    (hclosed : IsClosed edges)
    (hvalid : ValidAABB edges b)
    (hleft : px < b.minX) :
    winding_ref edges px py = 0 := by
  obtain ⟨y0, hchain⟩ := hclosed
  have hle : ∀ e ∈ edges, px < e.x0 ∧ px < e.x1 := by
    intro e hm
    have hv := hvalid e hm
    omega
  rw [chain_winding_left_telescope edges y0 y0 px py hchain hle]
  omega

/-! ## Headline Theorem 2: Outside Y-Bounds or Right of AABB -/

theorem winding_zero_outside_y_or_right (edges : List Edge) (b : AABB) (px py : Int)
    (hvalid : ValidAABB edges b)
    (hout : b.maxX < px ∨ py < b.minY ∨ b.maxY ≤ py) :
    winding_ref edges px py = 0 := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      have hv : b.minX ≤ e.x0 ∧ e.x0 ≤ b.maxX ∧ b.minX ≤ e.x1 ∧ e.x1 ≤ b.maxX ∧
                b.minY ≤ e.y0 ∧ e.y0 ≤ b.maxY ∧ b.minY ≤ e.y1 ∧ e.y1 ≤ b.maxY :=
        hvalid e (List.mem_cons_self ..)
      have hrest : ValidAABB rest b := fun e' hm => hvalid e' (List.mem_cons_of_mem e hm)
      have he0 : edgeWinding e px py = 0 := by
        rcases hout with hright | hylow | hyhigh
        · dsimp [edgeWinding]
          by_cases h0 : e.y0 ≤ py
          · rw [ite_eq_left h0]
            by_cases h1 : py < e.y1
            · rw [ite_eq_left h1]
              have hnp := isLeft_nonpos_when_right_up e px py ⟨h0, h1⟩ ⟨by omega, by omega⟩
              have hnot : ¬ (0 < isLeft e px py) := by omega
              rw [ite_eq_right hnot]
            · rw [ite_eq_right h1]
          · rw [ite_eq_right h0]
            by_cases h1 : e.y1 ≤ py
            · rw [ite_eq_left h1]
              have hnn := isLeft_nonneg_when_right_down e px py ⟨h1, by omega⟩ ⟨by omega, by omega⟩
              have hnot : ¬ (isLeft e px py < 0) := by omega
              rw [ite_eq_right hnot]
            · rw [ite_eq_right h1]
        · exact edgeWinding_outside_y e px py (by omega)
        · exact edgeWinding_outside_y e px py (by omega)
      dsimp only [winding_ref]
      rw [List.foldl_cons, he0, Int.zero_add]
      exact ih hrest

/-! ## Headline Theorem 3: Full Universal Equivalence (`winding_opt = winding_ref`) -/

theorem winding_opt_equiv (edges : List Edge) (b : AABB) (px py : Int)
    (hclosed : IsClosed edges)
    (hvalid : ValidAABB edges b) :
    winding_opt b edges px py = winding_ref edges px py := by
  dsimp only [winding_opt]
  split
  · rename_i hcond
    -- Early-exit branch: prove `winding_ref edges px py = 0`!
    have hdisj : px < b.minX ∨ b.maxX < px ∨ py < b.minY ∨ b.maxY ≤ py := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ((h1 | h2) | h3) | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    rcases hdisj with hleft | hout
    · exact (winding_zero_left_of_closed edges b px py hclosed hvalid hleft).symm
    · exact (winding_zero_outside_y_or_right edges b px py hvalid hout).symm
  · -- Inside AABB: prove Y-span filter equals unconditional foldl!
    have hfold : ∀ (es : List Edge) (init : Int),
        es.foldl (fun acc e =>
          if (e.y0 ≤ py && py < e.y1) || (e.y1 ≤ py && py < e.y0) then acc + edgeWinding e px py else acc) init =
        es.foldl (fun acc e => acc + edgeWinding e px py) init := by
      intro es
      induction es with
      | nil => intro init; rfl
      | cons e rest ih =>
          intro init
          simp only [List.foldl_cons]
          by_cases hstr : (e.y0 ≤ py ∧ py < e.y1) ∨ (e.y1 ≤ py ∧ py < e.y0)
          · have hb : ((e.y0 ≤ py && py < e.y1) || (e.y1 ≤ py && py < e.y0)) = true := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact hstr
            rw [ite_eq_left hb]; exact ih _
          · have hb : ((e.y0 ≤ py && py < e.y1) || (e.y1 ≤ py && py < e.y0)) = false := by
              cases h : ((e.y0 ≤ py && py < e.y1) || (e.y1 ≤ py && py < e.y0))
              · rfl
              · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
                exact absurd h hstr
            rw [ite_eq_right (by rw [hb]; decide), edgeWinding_outside_y e px py hstr, Int.add_zero]
            exact ih _
    exact hfold edges 0

end VeriCKernels.WindingNumber

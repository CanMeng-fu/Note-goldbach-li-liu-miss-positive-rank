import LiLiuMirrorEnergy

noncomputable section
open Finset MeasureTheory LiLiuPositiveRank
namespace LiLiuFlatMirror

def cell {r : ℕ} (f : ℝ → ℝ) (i : Fin (2*r)) (u : ℝ) :=
  f ((u - mirrorStart r i) / mirrorWidth r)

def tile {r : ℕ} (f : ℝ → ℝ) (e : ℝ) (i : Fin (2*r)) (u : ℝ) :=
  cell f i u + e * cell f i (1-u)

def tiles {r : ℕ} (f : ℝ → ℝ) (e : ℝ) (x : Fin (2*r) → ℝ) (u : ℝ) :=
  ∑ i, x i * tile f e i u

private theorem cell_active {r : ℕ} {f : ℝ → ℝ} (hf : ∀ t ∉ Set.Ioo (0:ℝ) 1, f t = 0)
    {i : Fin (2*r)} {u : ℝ} (hu : cell f i u ≠ 0) : mirrorCell r i u ≠ 0 := by
  have hi : (u-mirrorStart r i)/mirrorWidth r ∈ Set.Ioo (0:ℝ) 1 :=
    by_contra fun hn => hu (hf _ hn)
  simp [mirrorCell,mirrorProfile,hi.1,hi.2,Real.exp_ne_zero]

private theorem cell_disjoint {r : ℕ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ t ∉ Set.Ioo (0:ℝ) 1, f t = 0) (i : Fin (2*r)) (u : ℝ) :
    cell f i u = 0 ∨ cell f i (1-u) = 0 := by
  by_contra! hh
  linarith [(mirrorCell_left hr (cell_active hf hh.1)).2,(mirrorCell_left hr (cell_active hf hh.2)).2]

private theorem tile_sides {r : ℕ} {f : ℝ → ℝ} (hf : ∀ t ∉ Set.Ioo (0:ℝ) 1, f t = 0)
    {i : Fin (2*r)} {e u : ℝ} (hi : tile f e i u ≠ 0) :
    mirrorCell r i u ≠ 0 ∨ mirrorCell r i (1-u) ≠ 0 := by
  by_cases h : cell f i u = 0
  · right
    apply cell_active hf
    intro hh
    exact hi (by simp [tile,h,hh])
  · exact Or.inl (cell_active hf h)

private theorem tile_unique {r : ℕ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ t ∉ Set.Ioo (0:ℝ) 1, f t = 0) {i j : Fin (2*r)} {e u : ℝ}
    (hi : tile f e i u ≠ 0) (hj : tile f e j u ≠ 0) : i = j := by
  rcases tile_sides hf hi with a|a <;> rcases tile_sides hf hj with b|b
  · exact mirrorCell_unique hr a b
  · linarith [(mirrorCell_left hr a).2,(mirrorCell_left hr b).2]
  · linarith [(mirrorCell_left hr a).2,(mirrorCell_left hr b).2]
  · exact mirrorCell_unique hr a b

theorem tiles_support {r : ℕ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ t ∉ Set.Ioo (0:ℝ) 1, f t = 0) (e : ℝ) (x : Fin (2*r) → ℝ) :
    tsupport (tiles f e x) ⊆ Set.Icc (3/8:ℝ) (5/8) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  by_contra hn
  apply hu
  apply sum_eq_zero
  intro i _
  have h : tile f e i u = 0 := by
    by_contra hi
    apply hn
    rcases tile_sides hf hi with a|a <;> obtain ⟨hl,hh⟩ := mirrorCell_left hr a <;>
      constructor <;> linarith
  simp [h]

private theorem sq_tiles {r : ℕ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ t ∉ Set.Ioo (0:ℝ) 1, f t = 0) (e : ℝ) (x : Fin (2*r) → ℝ) (u : ℝ) :
    tiles f e x u ^ 2 = ∑ i, x i ^ 2 * tile f e i u ^ 2 := by
  simp_rw [← mul_pow]
  exact disjoint_sum_sq _ (fun i j hi hj =>
    tile_unique hr hf (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj))

theorem tiles_sup {r : ℕ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ t ∉ Set.Ioo (0:ℝ) 1, f t = 0) (hb : ∀ u, |f u| ≤ 1)
    (x : Fin (2*r) → ℝ) (u : ℝ) : tiles f 1 x u ^ 2 ≤ ∑ i, x i ^ 2 := by
  rw [sq_tiles hr hf]
  apply sum_le_sum
  intro i _
  have hc (v : ℝ) : cell f i v ^ 2 ≤ 1 := by
    simpa [cell] using pow_le_pow_left₀ (abs_nonneg _) (hb ((v-mirrorStart r i)/mirrorWidth r)) 2
  apply mul_le_of_le_one_right (sq_nonneg _)
  rcases cell_disjoint hr hf i u with h|h
  · simpa [tile,h] using hc (1-u)
  · simpa [tile,h] using hc u

theorem tiles_sup_bound {r : ℕ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ t ∉ Set.Ioo (0:ℝ) 1, f t = 0) {B : ℝ} (hb : ∀ u, |f u| ≤ B)
    (x : Fin (2*r) → ℝ) (u : ℝ) : tiles f 1 x u^2 ≤ B^2*(∑ i,x i^2) := by
  rw [sq_tiles hr hf,mul_sum]
  apply sum_le_sum
  intro i _
  have hc (v : ℝ) : cell f i v^2 ≤ B^2 := by
    simpa [cell] using pow_le_pow_left₀ (abs_nonneg _) (hb ((v-mirrorStart r i)/mirrorWidth r)) 2
  have ht : tile f 1 i u^2 ≤ B^2 := by
    rcases cell_disjoint hr hf i u with h|h <;> simp [tile,h,hc]
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (mul_comm ..)

theorem tiles_mass {r : ℕ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ t ∉ Set.Ioo (0:ℝ) 1, f t = 0) (hi : Integrable (fun u => f u ^ 2))
    {e : ℝ} (he : e^2=1) (x : Fin (2*r) → ℝ) :
    (∫ u, tiles f e x u ^ 2) = 2 * mirrorWidth r * (∫ u, f u ^ 2) * ∑ i, x i ^ 2 := by
  let w := mirrorWidth r
  have cI (i : Fin (2*r)) : Integrable (fun u => cell f i u ^ 2) :=
    (hi.comp_div (mirrorWidth_pos hr).ne').comp_sub_right _
  have tsq (i : Fin (2*r)) (u : ℝ) :
      tile f e i u^2 = cell f i u^2 + cell f i (1-u)^2 := by
    rcases cell_disjoint hr hf i u with h|h <;> simp [tile,h,mul_pow,he]
  have tI (i : Fin (2*r)) : Integrable (fun u => tile f e i u^2) := by
    simp_rw [tsq]
    exact (cI i).add ((cI i).comp_sub_left 1)
  have tm (i : Fin (2*r)) : (∫ u, tile f e i u^2) = 2*w*(∫ u, f u^2) := by
    simp_rw [tsq]
    rw [integral_add (cI i) ((cI i).comp_sub_left 1),
      integral_sub_left_eq_self (fun u => cell f i u^2) volume 1]
    have cv := integral_translate_scale (fun u => f u^2) (mirrorStart r i) (mirrorWidth_pos hr)
    change (∫ u, cell f i u^2) = w*(∫ u, f u^2) at cv
    rw [cv]
    ring
  simp_rw [sq_tiles hr hf]
  rw [integral_finsetSum _ (fun i _ => (tI i).const_mul _)]
  simp_rw [integral_const_mul,tm]
  rw [← sum_mul,mul_comm]

/-- Differentiation reverses the sign of the reflected half of every tile. -/
theorem tiles_deriv_apply {r : ℕ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (x : Fin (2*r) → ℝ) (u : ℝ) :
    deriv (tiles f 1 x) u = (mirrorWidth r)⁻¹ * tiles (deriv f) (-1) x u := by
  have hc (i : Fin (2*r)) (v : ℝ) : HasDerivAt (cell f i)
      (cell (deriv f) i v / mirrorWidth r) v := by
    have h := ((hf _).hasDerivAt).comp v
      (((hasDerivAt_id v).sub_const (mirrorStart r i)).div_const (mirrorWidth r))
    change HasDerivAt (fun t : ℝ => f ((t-mirrorStart r i)/mirrorWidth r)) _ v
    simpa [cell, Function.comp_def, div_eq_mul_inv] using h
  have ht (i : Fin (2*r)) : HasDerivAt (tile f 1 i)
      (tile (deriv f) (-1) i u / mirrorWidth r) u := by
    have href := (hc i (1-u)).comp u ((hasDerivAt_id u).const_sub 1)
    convert (hc i u).add href using 1
    · funext v
      simp [tile, Function.comp_def]
    · simp [tile, div_eq_mul_inv]
      ring
  have hs := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (ht i).const_mul (x i))).deriv
  change deriv (tiles f 1 x) u = _ at hs
  rw [hs, tiles, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end LiLiuFlatMirror

#print axioms LiLiuFlatMirror.tiles_sup_bound
#print axioms LiLiuFlatMirror.tiles_mass
#print axioms LiLiuFlatMirror.tiles_deriv_apply

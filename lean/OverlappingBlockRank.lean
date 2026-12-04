import DilatedResidueRank
import CommonPhysicalFamily

namespace LiLiuOverlappingBlocks

open ConditionalGoldbach GoldbachSpectral435 LiLiuPositiveRank LiLiuDilationBridge
open GoldbachSpectral435.FiniteDiscrepancy LiLiuResidueSquares MeasureTheory

/-- Mixed entry of the shifted real physical form, obtained by polarization. -/
noncomputable def mixedExcess (N d : ℕ) [NeZero N] (t : ℝ) (f g : ℝ → ℝ) : ℝ :=
  (residueExcess N d t (f+g) - residueExcess N d t f - residueExcess N d t g)/2

/-- A positive block of overlapping layers counts with its full dimension.
Additional directions need only dominate the loss from mixing with this
block, measured in the dual of its positive shifted form. -/
theorem rank_of_positive_block_and_gain {N d m l : ℕ} [NeZero N] (hd : 0 < d)
    (he : Even N) (hl : Real.exp 10 < (N:ℝ)) (hg : frozenLocalGRH N)
    (U : (Fin m → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (V : (Fin l → ℝ) →ₗ[ℝ] (ℝ → ℝ))
    (wu : ∀ x, FiniteModelWeight (U x)) (wv : ∀ y, FiniteModelWeight (V y))
    {t : ℝ} (ht : 0 < t) (loss : (Fin m → ℝ) → ℝ) (nonneg : ∀ x, 0 ≤ loss x)
    (hfar : ∀ y, y ≠ 0 → 0 < residueExcess N d t (V y))
    (hmain : ∀ x, x ≠ 0 → loss x < residueExcess N d t (U x))
    (hcross : ∀ x y, (mixedExcess N d t (U x) (V y))^2 ≤ loss x * residueExcess N d t (V y)) :
    let H := Lp ℂ 2 (hardyMeasure N)
    ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
      frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
      Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j : ℂ) • basis j) ∧
      ∃ ix : Fin (m+l) → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  classical
  let left : (Fin (m+l) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi fun i => LinearMap.proj (Fin.castAdd l i)
  let right : (Fin (m+l) → ℝ) →ₗ[ℝ] (Fin l → ℝ) :=
    LinearMap.pi fun j => LinearMap.proj (Fin.natAdd m j)
  let F := U.comp left + V.comp right
  have wf (a : Fin (m+l) → ℝ) : FiniteModelWeight (F a) :=
    Classical.choice (LiLiuCommonPhysicalFamily.weights.add_mem
      (show U (left a) ∈ LiLiuCommonPhysicalFamily.weights from ⟨wu _⟩)
      (show V (right a) ∈ LiLiuCommonPhysicalFamily.weights from ⟨wv _⟩))
  apply rank_of_dilated_residue_squares hd he hl hg F wf ht
  intro a unit
  have nz : a ≠ 0 := fun e => by simp [e] at unit
  have joint : left a ≠ 0 ∨ right a ≠ 0 := by
    by_contra! h
    apply nz
    funext i
    exact Fin.addCases (fun i => congrFun h.1 i) (fun j => congrFun h.2 j) i
  change 0 < residueExcess N d t (U (left a) + V (right a))
  by_cases x : left a = 0
  · have y := joint.resolve_left (not_not.mpr x)
    simpa [x] using hfar (right a) y
  by_cases y : right a = 0
  · simpa [y] using (nonneg _).trans_lt (hmain (left a) x)
  · have hv := hfar _ y
    have hm := hmain _ x
    have cs := hcross (left a) (right a)
    let c := mixedExcess N d t (U (left a)) (V (right a))
    let q := residueExcess N d t (V (right a))
    have sq0 : 0 ≤ (c+q)^2 := sq_nonneg _
    have pos := mul_lt_mul_of_pos_right hm hv
    change c^2 ≤ _ * q at cs
    change _ * q < _ * q at pos
    have e : residueExcess N d t (U (left a) + V (right a)) =
        residueExcess N d t (U (left a)) + q + 2*c := by dsimp [c,q,mixedExcess]; ring
    rw [e]
    have product : 0 < (residueExcess N d t (U (left a))+q+2*c)*q := by nlinarith [cs,pos,sq0]
    exact pos_of_mul_pos_left product hv.le

end LiLiuOverlappingBlocks

#print axioms LiLiuOverlappingBlocks.rank_of_positive_block_and_gain

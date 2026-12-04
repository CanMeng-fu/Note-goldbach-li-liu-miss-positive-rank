import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith

namespace LiLiuPositiveRank

/-- If the weights vanish on all eigenvalues above the cutoff, the signed
spectral sum is at most the cutoff times the total weight budget. -/
theorem spectral_sum_le_of_high_modes_zero {ι : Type*} (μ w : ι → ℝ)
    {t M U residual : ℝ} (ht : 0 ≤ t) (hw : ∀ j, 0 ≤ w j)
    (hwSum : HasSum w M) (hM : M ≤ U)
    (hResidual : HasSum (fun j => μ j * w j) residual)
    (hkill : ∀ j, t < μ j → w j = 0) :
    residual ≤ t * U := by
  refine (hasSum_le (fun j => ?_) hResidual (hwSum.mul_left t)).trans
    (mul_le_mul_of_nonneg_left hM ht)
  by_cases h : t < μ j
  · simp [hkill j h]
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (hw j)

/-- Square summability of the eigenvalue sequence makes the positive
superlevel set finite, including its multiplicities as distinct indices. -/
theorem finite_high_modes_of_summable_sq {ι : Type*} (μ : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (hμ : Summable (fun j => μ j ^ 2)) :
    {j | t < μ j}.Finite := by
  have hSmall := hμ.tendsto_cofinite_zero.eventually_lt_const (sq_pos_of_pos ht)
  apply (Filter.eventually_cofinite.mp hSmall).subset
  intro j hj
  change t < μ j at hj
  change ¬ μ j ^ 2 < t ^ 2
  nlinarith [mul_pos (sub_pos.mpr hj) (by linarith : 0 < μ j + t)]

/-- A cardinal lower bound for the superlevel set supplies distinct indices
in the form used by the frozen rank statement. -/
theorem exists_high_indices_of_card_le {ι : Type*} (μ : ι → ℝ) {t : ℝ}
    (hi : {j | t < μ j}.Finite) {r : ℕ} (hr : r ≤ hi.toFinset.card) :
    ∃ ix : Fin r → ι, Function.Injective ix ∧ ∀ j, t < μ (ix j) := by
  classical
  let S := hi.toFinset
  have hcard : r ≤ Fintype.card S := by simpa [S] using hr
  let e : Fin r ↪ S := (Fin.castLEEmb hcard).trans (Fintype.equivFin S).symm.toEmbedding
  refine ⟨fun i => (e i).val, Subtype.coe_injective.comp e.injective, fun i => ?_⟩
  exact hi.mem_toFinset.mp (e i).property

section Hilbert

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An eigenbasis gives the signed spectral sum for the actual quadratic form. -/
theorem spectral_residual_hasSum (basis : HilbertBasis ι ℂ E) (μ : ι → ℝ)
    (T : E →L[ℂ] E) (hEig : ∀ j, T (basis j) = (↑(μ j) : ℂ) • basis j) (v : E) :
    HasSum (fun j => μ j * ‖inner ℂ (basis j) v‖ ^ 2) (inner ℂ v (T v)).re := by
  have h : HasSum (fun j => (inner ℂ v (T (basis.repr v j • basis j))).re)
      (inner ℂ v (T v)).re :=
    (((basis.hasSum_repr v).mapL T).mapL (innerSL ℂ v)).mapL Complex.reCLM
  have hPoint (j : ι) : (inner ℂ v (T (basis.repr v j • basis j))).re =
      μ j * ‖inner ℂ (basis j) v‖ ^ 2 := by
    rw [map_smul, hEig, inner_smul_right, inner_smul_right, basis.repr_apply_apply,
      ← inner_conj_symm (𝕜 := ℂ) v (basis j), mul_left_comm, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simpa only [hPoint] using h

/-- Parseval's identity sums the weights used by the signed spectral form. -/
theorem spectral_weights_hasSum (basis : HilbertBasis ι ℂ E) (v : E) :
    HasSum (fun j => ‖inner ℂ (basis j) v‖ ^ 2) (‖v‖ ^ 2) := by
  rw [show ‖v‖ ^ 2 = (inner ℂ v v).re from norm_sq_eq_re_inner (𝕜 := ℂ) v]
  simpa only [one_mul, ContinuousLinearMap.id_apply] using
    spectral_residual_hasSum basis (fun _ => 1) (ContinuousLinearMap.id ℂ E)
      (fun j => by simp) v

end Hilbert

end LiLiuPositiveRank

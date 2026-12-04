import Mathlib

namespace LiLiuPositiveRank

/-- Fewer than `r` complex measurements on `2 * r` real coefficients have a common
kernel vector whose squared coefficients sum to one. -/
theorem exists_unit_kernel {r : ℕ} {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι < r)
    (L : (Fin (2 * r) → ℝ) →ₗ[ℝ] (ι → ℂ)) :
    ∃ a : Fin (2 * r) → ℝ, (∑ i, a i ^ 2) = 1 ∧ L a = 0 := by
  classical
  have hdim : Module.finrank ℝ (ι → ℂ) < Module.finrank ℝ (Fin (2 * r) → ℝ) := by
    simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex,
      Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  have hL : L x = 0 := LinearMap.mem_ker.mp hx
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx0 (funext h)
  let S := ∑ i, x i ^ 2
  have hS : 0 < S := Finset.sum_pos' (fun i _ => sq_nonneg (x i))
    ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  refine ⟨(Real.sqrt S)⁻¹ • x, ?_, by rw [map_smul, hL, smul_zero]⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
  change (Real.sqrt S ^ 2)⁻¹ * S = 1
  rw [Real.sq_sqrt hS.le, inv_mul_cancel₀ hS.ne']

end LiLiuPositiveRank

import Mathlib

namespace LiLiuPositiveRank

/-- If two copies of a real quadratic form are collectively positive on a
real space of dimension `2*k`, the original form has a positive `k`-plane.
The parameter space is given as complex coordinates to match the test families. -/
theorem real_tests_of_positive_double {k : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (Q : QuadraticForm ℝ E) (U V : (Fin k → ℂ) →ₗ[ℝ] E)
    (hpos : ∀ z, ‖z‖ = 1 → 0 < Q (U z) + Q (V z)) :
    ∃ L : (Fin k → ℝ) →ₗ[ℝ] E, Function.Injective L ∧
      ∀ x, x ≠ 0 → 0 < Q (L x) := by
  classical
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  let S := {i | 0 < w i}
  let P : E →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun i =>
    (LinearMap.proj i.val).comp e.toLinearEquiv.toLinearMap
  have hnon (x : E) (hx : P x = 0) : Q x ≤ 0 := by
    rw [← e.map_app x, QuadraticMap.weightedSumSquares_apply]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < w i
    · have hz : e x i = 0 := congrFun hx ⟨i, hi⟩
      simp [hz]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (mul_self_nonneg _)
  let D := (P.comp U).prod (P.comp V)
  have hD : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    by_contra hne
    let c : ℝ := ‖z‖⁻¹
    have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hne)
    have hunit : ‖c • z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hzero : D (c • z) = 0 := by rw [map_smul, LinearMap.mem_ker.mp hz, smul_zero]
    have hu : P (U (c • z)) = 0 := congrArg Prod.fst hzero
    have hv : P (V (c • z)) = 0 := congrArg Prod.snd hzero
    exact (not_lt_of_ge (add_nonpos (hnon _ hu) (hnon _ hv))) (hpos _ hunit)
  have hdim := LinearMap.finrank_le_finrank_of_injective hD
  have hdim' : k * 2 ≤ Fintype.card S + Fintype.card S := by
    simpa only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
      Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, mul_one] using hdim
  have hk : k ≤ sigPos Q := by
    rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩, ← Set.fintypeCard_eq_ncard]
    change k ≤ Fintype.card S
    omega
  obtain ⟨W, hW, hWpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have hle : Module.finrank ℝ (Fin k → ℝ) ≤ Module.finrank ℝ W := by simpa [hW] using hk
  obtain ⟨L, hL⟩ := finrank_le_iff_exists_linearMap.mp hle
  refine ⟨W.subtype.comp L, Subtype.val_injective.comp hL, ?_⟩
  intro x hx
  exact hWpos (L x) (fun he => hx (hL (he.trans L.map_zero.symm)))

/-- A complex positive compression of a real matrix yields an equally large
real positive compression. Only the symmetric part contributes to either
real-valued quadratic form. -/
theorem real_tests_of_complex_matrix {k m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (C : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (hpos : ∀ z, ‖z‖ = 1 →
      0 < (∑ i, ∑ j, star (C z i) * (C z j * (A i j : ℂ))).re) :
    ∃ L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ), Function.Injective L ∧
      ∀ x, x ≠ 0 → 0 < ∑ i, ∑ j, L x i * A i j * L x j := by
  let Q : QuadraticForm ℝ (Fin m → ℝ) := A.toBilin'.toQuadraticMap
  let U : (Fin k → ℂ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i =>
    Complex.reLm.comp (((LinearMap.proj i).comp C).restrictScalars ℝ)
  let V : (Fin k → ℂ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i =>
    Complex.imLm.comp (((LinearMap.proj i).comp C).restrictScalars ℝ)
  have hQ (x : Fin m → ℝ) : Q x = ∑ i, ∑ j, x i * A i j * x j :=
    Matrix.toBilin'_apply A x x
  have hsplit : ∀ z, ‖z‖ = 1 → 0 < Q (U z) + Q (V z) := by
    intro z hz
    convert hpos z hz using 1
    simp only [hQ, Complex.re_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (C z i).re * A i j * (C z j).re + (C z i).im * A i j * (C z j).im = _
    simp [Complex.mul_re, Complex.mul_im]
    ring
  simpa only [hQ] using real_tests_of_positive_double Q U V hsplit

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.real_tests_of_positive_double
#print axioms LiLiuPositiveRank.real_tests_of_complex_matrix

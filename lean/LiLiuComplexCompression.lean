import LiLiuEvaluationRank

namespace LiLiuPositiveRank

open MeasureTheory

theorem rank_of_complex_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k : ℕ} (basis : HilbertBasis ℕ ℂ E) (μ : ℕ → ℝ) (T : E →L[ℂ] E)
    (hEig : ∀ j, T (basis j) = (μ j : ℂ) • basis j) (hSq : Summable (fun j => μ j ^ 2))
    (J : (Fin k → ℂ) →ₗ[ℂ] E) {t : ℝ} (ht : 0 < t)
    (hpos : ∀ x, x ≠ 0 → t * ‖J x‖^2 < (inner ℂ (J x) (T (J x))).re) :
    ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  classical
  let hi := finite_high_modes_of_summable_sq μ ht hSq
  apply exists_high_indices_of_card_le μ hi
  by_contra! hcard
  let S := hi.toFinset
  let L : (Fin k → ℂ) →ₗ[ℂ] (S → ℂ) := LinearMap.pi (fun j =>
    (innerSL ℂ (basis j.val)).toLinearMap.comp J)
  have hd : Module.finrank ℂ (S → ℂ) < Module.finrank ℂ (Fin k → ℂ) := by
    simpa [S] using hcard
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd)
  have hkill (j : ℕ) (hj : t < μ j) : ‖inner ℂ (basis j) (J x)‖ ^ 2 = 0 := by
    let i : S := ⟨j, hi.mem_toFinset.mpr hj⟩
    have hz : inner ℂ (basis j) (J x) = 0 := congrFun (LinearMap.mem_ker.mp hx) i
    simp [hz]
  exact (not_lt_of_ge (spectral_sum_le_of_high_modes_zero μ
    (fun j => ‖inner ℂ (basis j) (J x)‖ ^ 2) ht.le (fun _ => sq_nonneg _)
    (spectral_weights_hasSum basis (J x)) le_rfl (spectral_residual_hasSum basis μ T hEig (J x))
    hkill)) (hpos x hx0)

private theorem expand_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (V W : Fin m → E) (c : Fin m → ℂ) :
    inner ℂ (∑ i, c i • V i) (∑ j, c j • W j) =
      ∑ i, ∑ j, star (c i) * (c j * inner ℂ (V i) (W j)) := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [starRingEnd_apply]
  ring

/-- On any number m of strip points it suffices to find a k-dimensional complex
positive compression of the shifted arithmetic kernel matrix. -/
theorem rank_of_complex_kernel_compression {N k m : ℕ} [NeZero N] (hN : 1 < N)
    (hG : frozenLocalGRH N) (s : Fin m → ℂ) (hs : ∀ i, StripPoint N (s i))
    (C : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (hardyMeasure N))) (μ : ℕ → ℝ)
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N))
    (hT : frozenRealizes N T) (hEig : ∀ j, T (basis j) = (μ j : ℂ) • basis j)
    (hSq : Summable (fun j => μ j ^ 2)) {t : ℝ} (ht : 0 < t)
    (hm : ∀ x, x ≠ 0 →
      t * (∑ i, ∑ j, star (C x i) * (C x j * evaluationGram N (s i) (s j))).re <
        (∑ i, ∑ j, star (C x i) * (C x j * frozenHardyKernel N (s i) (s j))).re) :
    ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  let V := fun i => hardyEvalVector (hs i)
  let J : (Fin m → ℂ) →ₗ[ℂ] Lp ℂ 2 (hardyMeasure N) :=
    ∑ i, (LinearMap.proj i).smulRight (V i)
  have hJ (c) : J c = ∑ i, c i • V i := by simp [J, LinearMap.sum_apply]
  have hg (i j) : inner ℂ (V i) (V j) = evaluationGram N (s i) (s j) :=
    (hardyEval_eq_inner (hs i) _).symm.trans (hardyEval_of_evalVector (hs i) (hs j))
  have hk (i j) : inner ℂ (V i) (T (V j)) = frozenHardyKernel N (s i) (s j) :=
    (hardyEval_eq_inner (hs i) _).symm.trans
      ((frozenRealizes_iff_kernel_action hN hG T).mp hT _ _ (hs i) (hs j))
  apply rank_of_complex_test basis μ T hEig hSq (J.comp C) ht
  intro x hx
  rw [LinearMap.comp_apply, norm_sq_eq_re_inner (𝕜 := ℂ), hJ, map_sum]
  simp only [map_smul, expand_complex, hg, hk]
  exact hm x hx

end LiLiuPositiveRank

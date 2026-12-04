import LiLiuKernelRealization
import LiLiuPositiveRank

namespace LiLiuPositiveRank

open MeasureTheory

noncomputable def evaluationGram (N : ℕ) (s z : ℂ) : ℂ :=
  (∫ τ : ℝ, Complex.exp ((s + star z) * τ) / (hardyDensity N τ : ℂ)) /
    (2 * Real.pi : ℝ)

noncomputable def evaluationCombination {N k : ℕ} (s : Fin (2*k) → ℂ)
    (hs : ∀ i, StripPoint N (s i)) :
    (Fin (2*k) → ℝ) →ₗ[ℝ] Lp ℂ 2 (hardyMeasure N) :=
  ∑ i, (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (hardyEvalVector (hs i))).restrictScalars ℝ).comp
    (Complex.ofRealCLM.toLinearMap.comp (LinearMap.proj i))

private theorem quadratic_expansion {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V W : ι → E) (x : ι → ℝ) :
    inner ℂ (∑ i, (x i : ℂ) • V i) (∑ i, (x i : ℂ) • W i) =
    ∑ i, ∑ j, (x i : ℂ) * ((x j : ℂ) * inner ℂ (V i) (W j)) := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Strict positivity of the actual shifted kernel matrix at strip points
is sufficient for the full requested complex multiplicity. -/
theorem full_rank_of_strip_points {N k : ℕ} [NeZero N] (hN : 1 < N)
    (hG : frozenLocalGRH N) (s : Fin (2*k) → ℂ) (hs : ∀ i, StripPoint N (s i))
    (basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (hardyMeasure N))) (μ : ℕ → ℝ)
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N))
    (hT : frozenRealizes N T) (hEig : ∀ j, T (basis j) = (μ j : ℂ) • basis j)
    (hSq : Summable (fun j => μ j ^ 2)) {t : ℝ} (ht : 0 < t)
    (hmat : ∀ x : Fin (2*k) → ℝ, (∑ i, x i^2) = 1 →
      t * (∑ i, ∑ j, (x i : ℂ) * ((x j : ℂ) * evaluationGram N (s i) (s j))).re <
          (∑ i, ∑ j, (x i : ℂ) * ((x j : ℂ) * frozenHardyKernel N (s i) (s j))).re) :
    ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  apply rank_from_positive_tests basis μ T hEig hSq (evaluationCombination s hs) ht
  intro x hx
  have hK (i j) : inner ℂ (hardyEvalVector (hs i)) (T (hardyEvalVector (hs j))) =
      frozenHardyKernel N (s i) (s j) :=
    (hardyEval_eq_inner (hs i) _).symm.trans
      ((frozenRealizes_iff_kernel_action hN hG T).mp hT (s i) (s j) (hs i) (hs j))
  have hGij (i j) : inner ℂ (hardyEvalVector (hs i)) (hardyEvalVector (hs j)) =
      evaluationGram N (s i) (s j) :=
    (hardyEval_eq_inner (hs i) _).symm.trans (hardyEval_of_evalVector (hs i) (hs j))
  let V := fun i => hardyEvalVector (hs i)
  have hcomb : evaluationCombination s hs x = ∑ i, (x i : ℂ) • V i := by
    simp [evaluationCombination, V, LinearMap.sum_apply]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hcomb, map_sum]
  simp only [map_smul]
  rw [quadratic_expansion V V x, quadratic_expansion V (fun i => T (V i)) x]
  simp only [V, hK, hGij]
  exact hmat x hx

end LiLiuPositiveRank

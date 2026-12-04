import ConditionalGoldbach.Proofs.HardyArithmeticTheorems
import ConditionalGoldbach.Proofs.HardyReproducing
import LiLiuKernelRealization

namespace LiLiuHardyBridge

open MeasureTheory
open LiLiuPositiveRank
open scoped ComplexConjugate

theorem singularSeries_agrees (N : ℕ) :
    ConditionalGoldbach.singularSeries N = LiLiuPositiveRank.singularSeries N := by
  classical
  have hfactor (p : ℕ) :
      1 + MathlibNt.SieveTheory.SingularSeries.liuBaseDeviation p = twinFactor p := by
    unfold MathlibNt.SieveTheory.SingularSeries.liuBaseDeviation twinFactor
    split_ifs <;> ring
  rw [ConditionalGoldbach.singularSeries, MathlibNt.SieveTheory.SingularSeries.liuSingularSeries,
    MathlibNt.SieveTheory.SingularSeries.liuUniversalProduct]
  simp_rw [hfactor]
  rw [mul_comm (MathlibNt.SieveTheory.SingularSeries.liuCorrection N)]
  exact (mul_assoc 2 _ _).symm

theorem kernel_agrees (N : ℕ) [NeZero N] (s z : ℂ) :
    ConditionalGoldbach.weightedKernel N s z = frozenHardyKernel N s z := by
  classical
  simp only [ConditionalGoldbach.weightedKernel, ConditionalGoldbach.residual,
    ConditionalGoldbach.characterKernel, ConditionalGoldbach.oddCharacters,
    ConditionalGoldbach.logDerivative, ConditionalGoldbach.continuedModel,
    ConditionalGoldbach.densityEulerProduct, ConditionalGoldbach.diagonalSeries,
    ConditionalGoldbach.gammaQuotient, ConditionalGoldbach.mangoldt,
    frozenHardyKernel, kernelDiagonal, kernelEuler, kernelGammaRatio, singularSeries_agrees,
    ← sub_add_eq_sub_sub, Complex.conj_conj]
  rfl

theorem evalVector_agrees {N : ℕ} {s : ℂ} (hs : StripPoint N s) :
    (ConditionalGoldbach.evaluationVector s : ConditionalGoldbach.HardySpace
      (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta) = hardyEvalVector hs := by
  classical
  have h : ∃ v : ConditionalGoldbach.HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta,
      ∀ f, ConditionalGoldbach.fourierLaplace f s = ConditionalGoldbach.paperInner f v :=
    ⟨hardyEvalVector hs, hardyEval_eq_inner hs⟩
  rw [ConditionalGoldbach.evaluationVector, dite_eq_left h]
  apply ext_inner_right ℂ
  intro v
  exact (Classical.choose_spec h v).symm.trans (hardyEval_eq_inner hs v)

theorem gram_sine_formula {N : ℕ} {s z : ℂ}
    (hs : StripPoint N s) (hz : StripPoint N z) :
    hardyEval N (hardyEvalVector hz) s =
    ConditionalGoldbach.reproducingKernel (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta s z := by
  rw [← evalVector_agrees hz]
  exact ConditionalGoldbach.evaluationVector_reproducingKernel (hs.1.trans hs.2) hs hz

theorem realizes_of_upstream_pairing (N : ℕ) [NeZero N] (hN : 1 < N) (hG : frozenLocalGRH N)
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N))
    (hpair : ∀ (s z : ℂ), StripPoint N s → StripPoint N z →
       ConditionalGoldbach.weightedKernel N s z =
       ConditionalGoldbach.paperInner
          (T (ConditionalGoldbach.evaluationVector (a := ConditionalGoldbach.alpha N)
            (b := ConditionalGoldbach.beta) z))
          (ConditionalGoldbach.evaluationVector (a := ConditionalGoldbach.alpha N)
            (b := ConditionalGoldbach.beta) s)) : frozenRealizes N T := by
  apply (frozenRealizes_iff_kernel_action hN hG T).mpr
  intro s z hs hz
  have hp := hpair s z hs hz
  rw [evalVector_agrees hs, evalVector_agrees hz, kernel_agrees] at hp
  exact (hardyEval_eq_inner hs _).trans hp.symm

/-- The complete frozen spectrum predicate, prior to imposing its rank condition. -/
theorem actual_spectrum_of_growth (N : ℕ) [NeZero N]
    (hlarge : Real.exp 10 < (N : ℝ)) (hG : frozenLocalGRH N)
    (L Z : ℝ) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hlog : ∀ χ ∈ ConditionalGoldbach.oddCharacters N, ∀ s : ℂ,
      s.re ∈ Set.Icc (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta →
      ‖ConditionalGoldbach.logDerivative χ s‖ ≤ L * Real.log (N * (|s.im| + 2)) ^ 2)
    (hζ : ∀ w : ℂ, w.re ∈ Set.Icc (3 / 4) (1 - 2 * ConditionalGoldbach.alpha N) →
      ‖riemannZeta w‖ ≤ Z * (1 + |w.im|) ^ (1 / 4 : ℝ)) :
    ∃ (basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (hardyMeasure N))) (μ : ℕ → ℝ)
      (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N)),
      frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
      Summable (fun j => μ j ^ 2) ∧ ∀ j, T (basis j) = (μ j : ℂ) • basis j := by
  obtain ⟨hn, _, ha⟩ := ConditionalGoldbach.large_parameters hlarge
  let T := ConditionalGoldbach.residualOperator ha N
  obtain ⟨_, _, hc, hsa, _, ⟨data⟩, _⟩ :=
    ConditionalGoldbach.residualOperator_spec_of_growth N hlarge hG ha L Z hL hZ hlog hζ
  refine ⟨data.basis, data.values, T, ?_, hc, hsa, data.squareSummable, data.diagonal⟩
  exact realizes_of_upstream_pairing N (by omega) hG T
    (ConditionalGoldbach.residualOperator_pairing_of_growth N hlarge hG ha L Z hL hZ hlog hζ)

/-- The frozen arithmetic spectrum under precisely the modulus-local GRH. -/
theorem actual_spectrum_of_localGRH (N : ℕ) [NeZero N]
    (hlarge : Real.exp 10 < (N : ℝ)) (hG : frozenLocalGRH N) :
    ∃ (basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (hardyMeasure N))) (μ : ℕ → ℝ)
      (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N)),
      frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
      Summable (fun j => μ j ^ 2) ∧ ∀ j, T (basis j) = (μ j : ℂ) • basis j := by
  obtain ⟨_, _, ha⟩ := ConditionalGoldbach.large_parameters hlarge
  obtain ⟨L, Z, hL, hZ, hlog, hζ⟩ :=
    ConditionalGoldbach.arithmeticKernel_growth_inputs N hlarge hG ha
  exact actual_spectrum_of_growth N hlarge hG L Z hL hZ hlog hζ

end LiLiuHardyBridge

#print axioms LiLiuHardyBridge.actual_spectrum_of_growth
#print axioms LiLiuHardyBridge.actual_spectrum_of_localGRH

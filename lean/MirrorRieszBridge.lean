import ConditionalGoldbach.Proofs.QuadraticDensity
import LiLiuHardyVector

namespace LiLiuMirrorRieszBridge

open MeasureTheory Filter
open LiLiuPositiveRank

theorem derivativeWeight_formula {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf : DifferentiableAt ℝ f u) :
    ConditionalGoldbach.derivativeWeight f u = Real.sqrt u * (f u / 2 - u * deriv f u) := by
  unfold ConditionalGoldbach.derivativeWeight ConditionalGoldbach.companion
  have h := ((Real.hasDerivAt_sqrt hu.ne').mul hf.hasDerivAt).deriv
  change deriv (fun x => Real.sqrt x * f x) u = _ at h
  rw [h]
  have hs := Real.sq_sqrt hu.le
  have hn := (Real.sqrt_pos.mpr hu).ne'
  field_simp
  linear_combination (f u) * hs

theorem paperInner_mirror_eq_density (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (x : Fin (2*r) → ℝ)
    (v : ConditionalGoldbach.HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta) :
    ConditionalGoldbach.paperInner v (hardyVectorMap N r hN hr x) =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, v τ *
        (ConditionalGoldbach.derivativeWeight (mirrorTest r x) (Real.exp (-τ) / N) : ℂ) := by
  rw [← integral_const_mul]
  let μ := hardyMeasure N
  change (∫ τ : ℝ, inner ℂ ((hardyVectorMap N r hN hr x) τ) (v τ) ∂μ) = _
  have hraw : (∫ τ : ℝ, inner ℂ ((hardyVectorMap N r hN hr x) τ) (v τ) ∂μ) =
      ∫ τ : ℝ, v τ * (mirrorTimeValue N r x τ : ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hardyVectorMap_ae N r hN hr x] with τ hτ
    rw [hτ, RCLike.inner_apply, Complex.conj_ofReal]
  rw [hraw]
  dsimp only [μ, hardyMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul
    (hardyDensity_continuous N).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with τ
  rw [ENNReal.toReal_ofReal (hardyDensity_pos N τ).le, Complex.real_smul,
    derivativeWeight_formula (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr hN))
      ((mirrorTest_smooth x).differentiable (by simp) _)]
  simp only [mirrorTimeValue, physicalCoord, Complex.ofReal_div, Complex.ofReal_mul]
  have hw : (hardyDensity N τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hardyDensity_pos _ _).ne'
  have hc : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

theorem rieszVector_mirror_of_density (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (x : Fin (2*r) → ℝ)
    (hden : ∀ v : ConditionalGoldbach.HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta,
      ConditionalGoldbach.functionalValue N (mirrorTest r x) ConditionalGoldbach.sigmaStar v =
        (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, v τ *
          (ConditionalGoldbach.derivativeWeight (mirrorTest r x) (Real.exp (-τ) / N) : ℂ)) :
    ConditionalGoldbach.rieszVector (a := ConditionalGoldbach.alpha N) N (mirrorTest r x) =
      hardyVectorMap N r hN hr x := by
  classical
  have hpair (v) := (hden v).trans (paperInner_mirror_eq_density N r hN hr x v).symm
  have hex : ∃ V : ConditionalGoldbach.HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta,
      ∀ v, ConditionalGoldbach.functionalValue N (mirrorTest r x) ConditionalGoldbach.sigmaStar v =
        ConditionalGoldbach.paperInner v V := ⟨hardyVectorMap N r hN hr x, hpair⟩
  rw [ConditionalGoldbach.rieszVector, dite_eq_left hex]
  apply ext_inner_right ℂ
  intro v
  exact (Classical.choose_spec hex v).symm.trans (hpair v)

/-- Match a separately rescaled admissible weight to the unscaled test map. -/
theorem rieszVector_scaled_mirror_of_density (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (c : ℝ) (x : Fin (2*r) → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ u, φ u = c * mirrorTest r x u)
    (hden : ∀ v : ConditionalGoldbach.HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta,
      ConditionalGoldbach.functionalValue N φ ConditionalGoldbach.sigmaStar v =
        (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, v τ *
          (ConditionalGoldbach.derivativeWeight φ (Real.exp (-τ) / N) : ℂ)) :
    ConditionalGoldbach.rieszVector (a := ConditionalGoldbach.alpha N) N φ =
      c • hardyVectorMap N r hN hr x := by
  have heq : φ = mirrorTest r (c • x) := by
    funext u
    rw [hφ]
    simp [mirrorTest, Finset.mul_sum, mul_assoc]
  subst φ
  simpa only [map_smul] using rieszVector_mirror_of_density N r hN hr (c • x) hden

theorem rieszVector_scaled_mirror_of_isWeight (N r : ℕ) (hN : 0 < N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hr : 0 < r)
    (c : ℝ) (x : Fin (2*r) → ℝ) (φ : ℝ → ℝ) (hφ : ConditionalGoldbach.IsWeight φ)
    (hx : ∀ u, φ u = c * mirrorTest r x u) :
    ConditionalGoldbach.rieszVector (a := ConditionalGoldbach.alpha N) N φ =
      c • hardyVectorMap N r hN hr x := by
  have hl : 10 < Real.log N := by simpa using Real.log_lt_log (Real.exp_pos 10) hlarge
  have hstar : ConditionalGoldbach.sigmaStar ∈
      Set.Ioo (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta := by
    constructor
    · unfold ConditionalGoldbach.sigmaStar ConditionalGoldbach.alpha
      exact (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    · norm_num [ConditionalGoldbach.sigmaStar, ConditionalGoldbach.beta]
  exact rieszVector_scaled_mirror_of_density N r hN hr c x φ hx
    (ConditionalGoldbach.functionalValue_density N hN φ hφ _ hstar)

end LiLiuMirrorRieszBridge

#print axioms LiLiuMirrorRieszBridge.rieszVector_scaled_mirror_of_isWeight

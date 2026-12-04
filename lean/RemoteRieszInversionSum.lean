import RemoteRieszInverse
import ConditionalGoldbach.Definitions.Weights

open MeasureTheory Filter ConditionalGoldbach

namespace LiLiuRemoteRiesz

/-- Countable quadratic Riesz inversion on a positive vertical line under absolute convergence
of the coefficient series on that line. -/
theorem riesz_inversion_hasSum {ι : Type*} [Countable ι] {σ : ℝ} (hσ : 0 < σ)
    (u : ι → ℝ) (b : ι → ℂ) (hu : ∀ i, 0 < u i)
    (hb : Summable (fun i => ‖b i‖ * (u i)^(-σ))) :
    HasSum (fun i => b i * rieszWeight (u i))
      (verticalMellin σ (fun z => ∑' i, b i * (u i : ℂ)^(-z) * rieszKernel z)) := by
  let F := fun i (t : ℝ) => b i * (u i : ℂ)^(-ConditionalGoldbach.line σ t) *
    rieszKernel (ConditionalGoldbach.line σ t)
  let B := fun i (t : ℝ) => (‖b i‖ * (u i)^(-σ)) * ‖rieszKernel (ConditionalGoldbach.line σ t)‖
  have hint (i : ι) : Integrable (F i) := by
    simpa only [F, ConditionalGoldbach.line, mul_assoc] using
      (riesz_inverse_integrable hσ (hu i)).const_mul (b i)
  have hnorm (i : ι) (t : ℝ) : ‖F i t‖ = B i t := by
    simp [F, B, ConditionalGoldbach.line, Complex.norm_cpow_eq_rpow_re_of_pos (hu i)]
  have hmajor : Integrable (fun t => ∑' i, B i t) := by
    simp only [B, tsum_mul_right]
    exact (rieszKernel_verticalIntegrable hσ).norm.const_mul _
  have hs := hasSum_integral_of_dominated_convergence B (fun i => (hint i).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun t => (hnorm i t).le)
    (Eventually.of_forall fun t => hb.mul_right _) hmajor
    (Eventually.of_forall fun t =>
      (Summable.of_norm (by simpa only [hnorm,B] using hb.mul_right ‖rieszKernel (ConditionalGoldbach.line σ t)‖)).hasSum)
  have hscaled := hs.mul_left ((2*(Real.pi : ℂ))⁻¹)
  convert hscaled using 1
  · funext i
    rw [← riesz_inverse hσ (hu i)]
    simp only [F, mellinInv, ConditionalGoldbach.line, mul_assoc, integral_const_mul,
      smul_eq_mul, Complex.real_smul]
    have hc : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2*(Real.pi : ℂ))⁻¹ := by push_cast; rw [one_div]
    rw [hc]
    exact mul_left_comm _ _ _
  · rfl

theorem riesz_inversion_tsum {ι : Type*} [Countable ι] {σ : ℝ} (hσ : 0 < σ)
    (u : ι → ℝ) (b : ι → ℂ) (hu : ∀ i, 0 < u i)
    (hb : Summable (fun i => ‖b i‖ * (u i)^(-σ))) :
    (∑' i, b i * rieszWeight (u i)) =
      verticalMellin σ (fun z => ∑' i, b i * (u i : ℂ)^(-z) * rieszKernel z) :=
  (riesz_inversion_hasSum hσ u b hu hb).tsum_eq

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.riesz_inversion_hasSum
#print axioms LiLiuRemoteRiesz.riesz_inversion_tsum

import RemoteRieszWeight
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology

namespace LiLiuRemoteRiesz

def rieszKernel (s : ℂ) : ℂ := 2 / (s*(s+1)*(s+2))

private def line (b t : ℝ) : ℂ := (b : ℂ) + t*I

private lemma norm_line_add_sq (b t a : ℝ) :
    ‖line b t + (a : ℂ)‖^2 = (b+a)^2 + t^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [line, sq]

theorem rieszKernel_verticalIntegrable {b : ℝ} (hb : 0 < b) :
    VerticalIntegrable rieszKernel b := by
  change Integrable (fun t : ℝ => rieszKernel (line b t))
  have hmeas : Measurable rieszKernel :=
    (measurable_const (a := (2 : ℂ))).div
      ((measurable_id.mul (measurable_id.add_const (1 : ℂ))).mul (measurable_id.add_const 2))
  have hline : Continuous (line b) := by unfold line; fun_prop
  apply (integrable_inv_one_add_sq.const_mul (2/b)).mono'
    (hmeas.comp hline.measurable).aestronglyMeasurable
  filter_upwards with t
  have h0 : b ≤ ‖line b t‖ := by
    simpa [line, abs_of_pos hb] using Complex.abs_re_le_norm (line b t)
  have h1 := norm_line_add_sq b t 1
  have h2 := norm_line_add_sq b t 2
  simp only [ofReal_one, ofReal_ofNat] at h1 h2
  have h12 : ‖line b t + 1‖ ≤ ‖line b t + 2‖ := by
    nlinarith only [h1, h2, hb, norm_nonneg (line b t+1), norm_nonneg (line b t+2)]
  have hsq : 1+t^2 ≤ ‖line b t + 1‖ * ‖line b t + 2‖ := by
    have h := mul_le_mul_of_nonneg_left h12 (norm_nonneg (line b t+1))
    nlinarith only [h, h1, sq_nonneg b, hb]
  have hd : b*(1+t^2) ≤ ‖line b t‖ * (‖line b t+1‖*‖line b t+2‖) :=
    mul_le_mul h0 hsq (by positivity) (norm_nonneg _)
  change ‖rieszKernel (line b t)‖ ≤ (2/b)*(1+t^2)⁻¹
  rw [rieszKernel, norm_div, norm_mul, norm_mul, mul_assoc, Complex.norm_ofNat]
  calc
    _ ≤ (2 : ℝ)/(b*(1+t^2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hd
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

private theorem continuousAt_rieszWeight {y : ℝ} (hy : 0 < y) : ContinuousAt rieszWeight y := by
  have h : Continuous (fun t : ℝ => ((max (1-t) 0 : ℝ) : ℂ)^2) := by fun_prop
  apply h.continuousAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy] with t ht
  by_cases ht1 : t ≤ 1
  · simp [rieszWeight, ht.le, ht1]
  · simp [rieszWeight, ht1, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht1))]

private lemma transform_line {b : ℝ} (hb : 0 < b) (t : ℝ) :
    mellin rieszWeight (line b t) = rieszKernel (line b t) :=
  mellin_rieszWeight (by simpa [line] using hb)

theorem riesz_inverse_integrable {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    Integrable (fun t : ℝ => (y : ℂ)^(-((b : ℂ)+t*I)) * rieszKernel (b+t*I)) := by
  have hpow : Continuous (fun t : ℝ => (y : ℂ)^(-line b t)) := by
    apply Continuous.const_cpow
    · unfold line; fun_prop
    · exact Or.inl (ofReal_ne_zero.mpr hy.ne')
  have hnorm : ∀ᵐ t : ℝ, ‖(y : ℂ)^(-line b t)‖ ≤ y^(-b) := by
    filter_upwards with t
    simp [Complex.norm_cpow_eq_rpow_re_of_pos hy, line]
  exact (rieszKernel_verticalIntegrable hb).bdd_mul hpow.aestronglyMeasurable hnorm

theorem riesz_inverse {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    mellinInv b rieszKernel y = rieszWeight y := by
  have hv : VerticalIntegrable (mellin rieszWeight) b := by
    change Integrable (fun t : ℝ => mellin rieszWeight (line b t))
    simp_rw [transform_line hb]
    exact rieszKernel_verticalIntegrable hb
  have hi := mellinInv_mellin_eq b rieszWeight hy (mellinConvergent_rieszWeight hb) hv
    (continuousAt_rieszWeight hy)
  change (1/(2*Real.pi) : ℝ) •
    (∫ t : ℝ, (y : ℂ)^(-line b t) • mellin rieszWeight (line b t)) = _ at hi
  simp_rw [transform_line hb] at hi
  exact hi

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.rieszKernel_verticalIntegrable
#print axioms LiLiuRemoteRiesz.riesz_inverse_integrable
#print axioms LiLiuRemoteRiesz.riesz_inverse

import Conjectures.Goldbach.DyadicCellShortPrimeFloor

noncomputable section
open MeasureTheory
open scoped SchwartzMap FourierTransform ComplexConjugate

namespace LiLiuRemoteSelberg

/- The explicit real bump used in OAI.Ostmann.V1o7. -/
private def bump : ContDiffBump (0 : ℝ) := ⟨1/200, 1/100, by norm_num, by norm_num⟩

private def window : 𝓢(ℝ, ℂ) :=
  (bump.hasCompactSupport.toSchwartzMap bump.contDiff).postcompCLM Complex.ofRealCLM

private theorem window_apply (y : ℝ) : window y = (bump y : ℂ) := rfl

private theorem fourier_re_lower (t : ℝ) (ht : |t| ≤ 1) :
    (∫ y : ℝ, bump y) / 2 ≤ (𝓕 window t).re := by
  let phase : ℝ → ℂ := fun y => Complex.exp ((-2 * Real.pi * y * t : ℝ) * Complex.I)
  have hc : HasCompactSupport (fun y : ℝ => window y) := by
    change HasCompactSupport (Complex.ofReal ∘ (bump : ℝ → ℝ))
    exact bump.hasCompactSupport.comp_left (show Complex.ofReal 0 = 0 by simp)
  have hi : Integrable (fun y : ℝ => phase y * window y) :=
    (by fun_prop : Continuous (fun y : ℝ => phase y * window y)).integrable_of_hasCompactSupport hc.mul_left
  have hu : Integrable (bump : ℝ → ℝ) :=
    bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport
  have hphase (y : ℝ) : (phase y * window y).re = Real.cos (-2 * Real.pi * y * t) * bump y := by
    simp only [phase, window_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hire := hi.re
  change Integrable (fun y => (phase y * window y).re) at hire
  have hint : Integrable (fun y : ℝ => Real.cos (-2 * Real.pi * y * t) * bump y) := by
    simpa only [hphase] using hire
  have he : (𝓕 window t).re = ∫ y : ℝ, Real.cos (-2 * Real.pi * y * t) * bump y := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    change (∫ y : ℝ, phase y * window y).re = _
    have hh := integral_re hi
    change (∫ y : ℝ, (phase y * window y).re) = (∫ y : ℝ, phase y * window y).re at hh
    rw [←hh]
    simp only [hphase]
  rw [he, div_eq_mul_inv, ←integral_mul_const]
  apply integral_mono (hu.mul_const _) hint
  intro y
  by_cases hy : bump y = 0
  · simp [hy]
  have hs : |y| < 1/100 := by
    have hm : y ∈ Function.support bump := hy
    rw [bump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
    exact hm
  have hang : |(-2 * Real.pi * y * t)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (show (0:ℝ)<2 by norm_num), abs_of_pos Real.pi_pos]
    have hh := mul_le_mul hs.le ht (abs_nonneg t) (by norm_num : (0:ℝ)≤1/100)
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hcos : (1/2:ℝ) ≤ Real.cos (-2*Real.pi*y*t) := by
    have hs' := abs_le.mp hang
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := -2*Real.pi*y*t)]
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using mul_le_mul_of_nonneg_right hcos (bump.nonneg' y)

theorem exists_positive_ratio_window :
    ∃ (b : ℝ) (W : 𝓢(ℝ, ℂ)), 0 < b ∧
      (∀ x, 1 ≤ |x| → W x = 0) ∧ (∀ x, ‖W x‖ ≤ 1) ∧
      (∀ x, (W x).im = 0 ∧ 0 ≤ (W x).re) ∧ (∀ t, |t| ≤ 1 → b ≤ ‖𝓕 W t‖) := by
  have hm : 0 < ∫ y : ℝ, bump y := by
    apply integral_pos_of_integrable_nonneg_ne_zero bump.continuous
      (bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport) bump.nonneg'
    have hz : bump (0 : ℝ) = 1 := bump.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, dist_self]; exact bump.rIn_pos.le)
    rw [hz]
    norm_num
  refine ⟨_,window,div_pos hm (by norm_num : (0:ℝ)<2),?_,?_,?_,?_⟩
  · intro x hx
    have hz : bump x = 0 := bump.zero_of_le_dist (by
      change 1/100 ≤ |x-0|
      rw [sub_zero]
      linarith)
    simp only [window_apply,hz,Complex.ofReal_zero]
  · intro x
    rw [window_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump.nonneg' x)]
    exact bump.le_one
  · intro x
    exact ⟨rfl,bump.nonneg' x⟩
  · exact fun t ht => (fourier_re_lower t ht).trans (Complex.re_le_norm _)

/-- Applies also when the two arguments are translated and scaled independently. -/
theorem positive_window_cross {W : ℝ → ℂ} (hW : ∀ x, (W x).im=0 ∧ 0≤(W x).re) (u v : ℝ) :
    0 ≤ (W u*conj (W v)).re ∧ (W u*conj (W v)).im=0 := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    (hW u).1,(hW v).1,neg_zero,zero_mul,mul_zero,sub_zero,add_zero]
  exact ⟨mul_nonneg (hW u).2 (hW v).2,trivial⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.exists_positive_ratio_window
#print axioms LiLiuRemoteSelberg.positive_window_cross

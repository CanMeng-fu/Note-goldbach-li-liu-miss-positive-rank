import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set Filter
open scoped Topology

namespace LiLiuRemoteMoment

private lemma norm_integrand {u : ℂ} {x : ℝ} (hx : 0 ≤ x) :
    ‖(x : ℂ) * Complex.exp (-u * x)‖ = x * Real.exp (-u.re * x) := by
  simp [Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp]

theorem integrableOn_moment {u : ℂ} (hu : 0 < u.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * Complex.exp (-u * x)) (Ioi 0) := by
  apply (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).mp
  have h : IntegrableOn (fun x : ℝ => x * Real.exp (-u.re * x)) (Ioi 0) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num)
      zero_lt_one hu)
  exact h.congr_fun (fun x hx => (norm_integrand hx.le).symm) measurableSet_Ioi

/-- First moment of a decaying complex exponential above a nonnegative cutoff. -/
theorem integral_moment_Ioi {u : ℂ} (hu : 0 < u.re) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℝ in Ioi a, (x : ℂ) * Complex.exp (-u * x)) =
      Complex.exp (-u * a) * ((a : ℂ) / u + 1 / u^2) := by
  have hune : u ≠ 0 := by intro h; simp [h] at hu
  have hdec : Tendsto (fun x : ℝ => Complex.exp (-u * x)) atTop (𝓝 0) := by
    simpa [Complex.tendsto_exp_nhds_zero_iff] using
      tendsto_const_nhds.neg_mul_atTop (show -u.re < 0 by linarith) tendsto_id
  have hmoment : Tendsto (fun x : ℝ => (x : ℂ) * Complex.exp (-u * x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hr : Tendsto (fun x : ℝ => x * Real.exp (-u.re * x)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 u.re hu
    apply hr.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (norm_integrand hx).symm
  let F := fun x : ℝ => -((x : ℂ) / u + 1 / u^2) * Complex.exp (-u * x)
  have hF : Tendsto F atTop (𝓝 0) := by
    have h := ((hmoment.div_const u).add (hdec.div_const (u^2))).neg
    simp only [zero_div, add_zero, neg_zero] at h
    exact h.congr (fun x => by dsimp [F]; ring)
  have hD (x : ℝ) : HasDerivAt F ((x : ℂ) * Complex.exp (-u * x)) x := by
    have hl := (((hasDerivAt_id' (x : ℂ)).div_const u).add_const (1 / u^2)).neg
    have he := (Complex.hasDerivAt_exp (-u * x)).comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).const_mul (-u))
    convert (hl.mul he).comp_ofReal using 1
    · rfl
    · change (x : ℂ) * Complex.exp (-u * x) = -(1 / u) * Complex.exp (-u * x) +
        (-((x : ℂ) / u + 1 / u^2)) * (Complex.exp (-u * x) * (-u * 1))
      field_simp
      ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun x _ => hD x)
    ((integrableOn_moment hu).mono_set (Ioi_subset_Ioi ha)) hF
  rw [h]
  dsimp [F]
  ring

theorem integral_moment_Ioi_zero {u : ℂ} (hu : 0 < u.re) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) * Complex.exp (-u * x)) = 1 / u^2 := by
  simpa using integral_moment_Ioi hu (le_refl (0 : ℝ))

theorem integral_moment_Ioi_one {u : ℂ} (hu : 0 < u.re) :
    (∫ x : ℝ in Ioi 1, (x : ℂ) * Complex.exp (-u * x)) =
      Complex.exp (-u) * (1 / u + 1 / u^2) := by
  simpa using integral_moment_Ioi hu (zero_le_one : (0 : ℝ) ≤ 1)

theorem integral_exp_Ioi_one {u : ℂ} (hu : 0 < u.re) :
    (∫ x : ℝ in Ioi 1, Complex.exp (-u * x)) = Complex.exp (-u) / u := by
  simpa using integral_exp_mul_complex_Ioi (a := -u) (by simpa using hu) 1

theorem integral_moment_zero_one {u : ℂ} (hu : 0 < u.re) :
    (∫ x in (0 : ℝ)..1, (x : ℂ) * Complex.exp (-u * x)) =
      1 / u^2 - Complex.exp (-u) * (1 / u + 1 / u^2) := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_moment hu) zero_le_one,
    integral_moment_Ioi_zero hu, integral_moment_Ioi_one hu]

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.integral_moment_Ioi
#print axioms LiLiuRemoteMoment.integral_moment_Ioi_zero
#print axioms LiLiuRemoteMoment.integral_moment_Ioi_one
#print axioms LiLiuRemoteMoment.integral_exp_Ioi_one
#print axioms LiLiuRemoteMoment.integral_moment_zero_one

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open Set Filter MeasureTheory
open scoped Topology

namespace LiLiuRemoteRiesz

/-- Bound for the rational quadratic Riesz kernel on a vertical line left of zero. -/
theorem norm_kernel_le_of_re {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1/2)
    (z : ℂ) (hz : z.re = -δ) :
    ‖2 / (z * (z+1) * (z+2))‖ ≤ 32/δ/(1+|z.im|)^3 := by
  let T := 1+|z.im|
  have ht : 0 < T := by dsimp [T]; positivity
  have hz₀ : δ ≤ ‖z‖ := by simpa [hz, abs_of_pos hδ] using Complex.abs_re_le_norm z
  have hz₁ : 1-δ ≤ ‖z+1‖ := by simpa [hz, add_comm, sub_eq_add_neg] using Complex.re_le_norm (z+1)
  have hz₂ : 2-δ ≤ ‖z+2‖ := by simpa [hz, add_comm, sub_eq_add_neg] using Complex.re_le_norm (z+2)
  have im₀ := Complex.abs_im_le_norm z
  have im₁ : |z.im| ≤ ‖z+1‖ := by simpa using Complex.abs_im_le_norm (z+1)
  have im₂ : |z.im| ≤ ‖z+2‖ := by simpa using Complex.abs_im_le_norm (z+2)
  have h₀ : δ*T/2 ≤ ‖z‖ := by
    dsimp [T]
    nlinarith only [hz₀, im₀, mul_nonneg (show 0 ≤ 1-δ by linarith) (abs_nonneg z.im)]
  have h₁ : T/4 ≤ ‖z+1‖ := by dsimp [T]; linarith [abs_nonneg z.im]
  have h₂ : T/2 ≤ ‖z+2‖ := by dsimp [T]; linarith
  have hprod := mul_le_mul (mul_le_mul h₀ h₁ (by positivity) (norm_nonneg _)) h₂
    (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hp : 0 < ‖z‖ * ‖z+1‖ * ‖z+2‖ := lt_of_lt_of_le (by positivity) hprod
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
  change 2 / (‖z‖ * ‖z+1‖ * ‖z+2‖) ≤ 32/δ/T^3
  rw [div_div, div_le_div_iff₀ hp (by positivity)]
  linarith only [hprod]

theorem norm_kernel_neg_add_I_le {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1/2) (t : ℝ) :
    let z := -(δ : ℂ) + (t : ℂ)*Complex.I
    ‖2 / (z * (z+1) * (z+2))‖ ≤ 32/δ/(1+|t|)^3 := by
  simpa using norm_kernel_le_of_re hδ hh (-(δ : ℂ) + (t : ℂ)*Complex.I) (by simp)

/-- The full-line integrable majorant for the contour estimate has exact mass two. -/
theorem integral_one_div_one_add_abs_sq :
    (∫ t : ℝ, 1 / (1+|t|)^2) = 2 := by
  have hd (x : ℝ) (hx : x ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t : ℝ => -(1+t)⁻¹) (1/(1+x)^2) x := by
    have hn : 1+x ≠ 0 := by have := hx.out; linarith
    convert (((hasDerivAt_id' x).const_add 1).inv hn).neg using 1
    ring
  have ht : Tendsto (fun t : ℝ => -(1+t)⁻¹) atTop (𝓝 0) := by
    have hl : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_id
    simpa [Pi.neg_apply, Pi.inv_apply] using hl.inv_tendsto_atTop.neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ => by positivity) ht
  rw [integral_comp_abs (f := fun t : ℝ => 1/(1+t)^2)]
  have hc : (∫ x in Ioi (0:ℝ), 1/(1+x)^2) = 1 := by simpa only [add_zero, inv_one, sub_neg_eq_add, zero_add] using h
  rw [hc, mul_one]

theorem integrable_one_div_one_add_abs_sq : Integrable (fun t : ℝ => 1/(1+|t|)^2) := by
  by_contra hn
  have hz := integral_undef hn
  rw [integral_one_div_one_add_abs_sq] at hz
  norm_num at hz

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.norm_kernel_le_of_re
#print axioms LiLiuRemoteRiesz.norm_kernel_neg_add_I_le
#print axioms LiLiuRemoteRiesz.integral_one_div_one_add_abs_sq
#print axioms LiLiuRemoteRiesz.integrable_one_div_one_add_abs_sq

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace LiLiuRemoteSelberg

/-- The quadratic Fourier moment of a Schwartz window is finite. -/
theorem fourier_window_moment_integrable (W : 𝓢(ℝ, ℂ)) :
    Integrable (fun y : ℝ => ‖𝓕 W y‖^2 * (1 + |y|)^2) := by
  let F := 𝓕 W
  let B := (SchwartzMap.seminorm ℝ 0 0) F
  have h₀ := F.integrable_pow_mul volume 0
  have h₁ := F.integrable_pow_mul volume 1
  have h₂ := F.integrable_pow_mul volume 2
  have hm := ((h₀.add (h₁.const_mul 2)).add h₂).const_mul B
  apply hm.mono' ((F.continuous.norm.pow 2).mul ((continuous_const.add continuous_abs).pow 2)).aestronglyMeasurable
  filter_upwards [] with y
  change ‖‖F y‖^2 * (1 + |y|)^2‖ ≤ B * ((‖y‖^0 * ‖F y‖ + 2 * (‖y‖^1 * ‖F y‖)) + ‖y‖^2 * ‖F y‖)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), Real.norm_eq_abs]
  calc
    ‖F y‖^2 * (1+|y|)^2 ≤ (B * ‖F y‖) * (1+|y|)^2 := by
      rw [sq (‖F y‖)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ F y) (norm_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem fourier_window_moment_nonneg (W : 𝓢(ℝ, ℂ)) :
    0 ≤ ∫ y : ℝ, ‖𝓕 W y‖^2 * (1 + |y|)^2 :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The Fourier-side fourth moment of a Schwartz window is finite. -/
theorem fourier_window_moment_four_integrable (W : 𝓢(ℝ, ℂ)) :
    Integrable (fun y : ℝ => ‖𝓕 W y‖^2 * (1 + |y|)^4) := by
  let F := 𝓕 W
  let B := (SchwartzMap.seminorm ℝ 0 0) F
  have h (k : ℕ) := F.integrable_pow_mul volume k
  have hsum := (((((h 0).add ((h 1).const_mul 4)).add ((h 2).const_mul 6)).add
    ((h 3).const_mul 4)).add (h 4)).const_mul B
  apply hsum.mono' ((F.continuous.norm.pow 2).mul
    ((continuous_const.add continuous_abs).pow 4)).aestronglyMeasurable
  filter_upwards [] with y
  change ‖‖F y‖^2 * (1 + |y|)^4‖ ≤ B * ((((‖y‖^0 * ‖F y‖ + 4*(‖y‖^1 * ‖F y‖)) +
    6*(‖y‖^2 * ‖F y‖)) + 4*(‖y‖^3 * ‖F y‖)) + ‖y‖^4 * ‖F y‖)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  calc
    ‖F y‖^2 * (1 + |y|)^4 ≤ (B * ‖F y‖) * (1 + |y|)^4 := by
      rw [sq (‖F y‖)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ F y) (norm_nonneg _))
        (by positivity)
    _ = _ := by ring

theorem fourier_window_moment_four_nonneg (W : 𝓢(ℝ, ℂ)) :
    0 ≤ ∫ y : ℝ, ‖𝓕 W y‖^2 * (1 + |y|)^4 :=
  integral_nonneg fun _ => by positivity

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.fourier_window_moment_integrable
#print axioms LiLiuRemoteSelberg.fourier_window_moment_nonneg
#print axioms LiLiuRemoteSelberg.fourier_window_moment_four_integrable
#print axioms LiLiuRemoteSelberg.fourier_window_moment_four_nonneg

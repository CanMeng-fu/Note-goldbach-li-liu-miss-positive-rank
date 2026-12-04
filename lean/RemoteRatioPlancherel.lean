import Conjectures.Goldbach.DyadicCellShortPrimeFloor

open Finset MeasureTheory OAI.Ostmann
open scoped SchwartzMap FourierTransform ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Plancherel's identity for a finite sum of translated windows of width `1/T`. -/
theorem ratio_window_plancherel {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ)
    (W : 𝓢(ℝ, ℂ)) {T : ℝ} (hT : 0 < T) :
    T * (∫ x : ℝ, ‖∑ j, a j * W ((x-ξ j)/(1/T))‖^2) =
      ∫ y : ℝ, ‖𝓕 W y‖^2 * ‖∑ j, a j * Vv (-(ξ j*(T*y)))‖^2 := by
  let h := 1/T
  have hh : 0 < h := one_div_pos.mpr hT
  let P := V5v W h hh a ξ
  let G (y : ℝ) := ‖𝓕 W y‖^2 * ‖∑ j, a j * Vv (-(ξ j*(T*y)))‖^2
  have hFT (t : ℝ) : ‖𝓕 P t‖^2 = h^2 * G (t/T) := by
    have hdiv : h*t = t/T := by dsimp [h]; ring
    have hmul : T*(t/T) = t := by field_simp
    simp only [P, Vyj, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
      G, hdiv, hmul, mul_assoc]
  have hdil : (∫ t : ℝ, G (t/T)) = T * ∫ y : ℝ, G y := by
    simpa only [abs_of_pos hT, smul_eq_mul] using Measure.integral_comp_div G T
  change T * (∫ x : ℝ, ‖∑ j, a j * W ((x-ξ j)/h)‖^2) = ∫ y : ℝ, G y
  calc
    _ = T * (∫ x : ℝ, ‖P x‖^2) := by simp only [P, Vjh]
    _ = T * (∫ t : ℝ, ‖𝓕 P t‖^2) := by rw [SchwartzMap.integral_norm_sq_fourier]
    _ = T * (h^2 * (T * ∫ y : ℝ, G y)) := by simp only [hFT, integral_const_mul, hdil]
    _ = _ := by dsimp only [h]; field_simp

private noncomputable def singleWindow (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (a : ℂ) (ξ : ℝ) :=
  V5v W h hh (fun _ : Unit => a) (fun _ => ξ)

private theorem singleWindow_apply (W : 𝓢(ℝ, ℂ)) {h : ℝ} (hh : 0 < h) (a : ℂ) (ξ x : ℝ) :
    singleWindow W h hh a ξ x = a * W ((x-ξ)/h) := by
  simp [singleWindow, Vjh]

private theorem singleWindow_fourier (W : 𝓢(ℝ, ℂ)) {h : ℝ} (hh : 0 < h) (a : ℂ) (ξ t : ℝ) :
    𝓕 (singleWindow W h hh a ξ) t = (h : ℂ) * 𝓕 W (h*t) * (a * Vv (-(ξ*t))) := by
  simp [singleWindow, Vyj]

private theorem schwartz_cross_integrable (P Q : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ => P x * conj (Q x)) :=
  (P.memLp 2).integrable_mul (Q.memLp 2).star

theorem ratio_cross_window_integrable (W : 𝓢(ℝ, ℂ)) (a b : ℂ) (ξ ζ : ℝ)
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : ℝ => (a * W ((x-ξ)/(1/T)) * conj (b * W ((x-ζ)/(1/T)))).re) := by
  have hh := one_div_pos.mpr hT
  simpa only [singleWindow_apply, RCLike.re_eq_complex_re] using
    (schwartz_cross_integrable (singleWindow W (1/T) hh a ξ) (singleWindow W (1/T) hh b ζ)).re

theorem ratio_cross_fourier_integrable (W : 𝓢(ℝ, ℂ)) (a b : ℂ) (ξ ζ T : ℝ) :
    Integrable (fun y : ℝ => ‖𝓕 W y‖^2 *
      (a * Vv (-(ξ*(T*y))) * conj (b * Vv (-(ζ*(T*y))))).re) := by
  refine ((Vci (𝓕 W)).mul_const (‖a‖*‖b‖)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold Vv
    fun_prop
  · filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (Complex.abs_re_le_norm _).trans_eq (by simp)

/-- The real mixed Plancherel identity for two independently translated windows. -/
theorem ratio_window_cross_plancherel (W : 𝓢(ℝ, ℂ)) (a b : ℂ) (ξ ζ : ℝ)
    {T : ℝ} (hT : 0 < T) :
    T * (∫ x : ℝ, (a * W ((x-ξ)/(1/T)) * conj (b * W ((x-ζ)/(1/T)))).re) =
      ∫ y : ℝ, ‖𝓕 W y‖^2 * (a * Vv (-(ξ*(T*y))) * conj (b * Vv (-(ζ*(T*y))))).re := by
  let h := 1/T
  have hh : 0 < h := one_div_pos.mpr hT
  let P := singleWindow W h hh a ξ
  let Q := singleWindow W h hh b ζ
  let G (y : ℝ) := ‖𝓕 W y‖^2 * (a * Vv (-(ξ*(T*y))) * conj (b * Vv (-(ζ*(T*y))))).re
  have hparseval : (∫ x : ℝ, (P x * conj (Q x)).re) =
      ∫ t : ℝ, (𝓕 P t * conj (𝓕 Q t)).re := by
    have hex := SchwartzMap.integral_inner_fourier_fourier Q P
    simp only [RCLike.inner_apply] at hex
    exact (integral_re (schwartz_cross_integrable P Q)).trans
      ((congrArg Complex.re hex.symm).trans (integral_re (schwartz_cross_integrable (𝓕 P) (𝓕 Q))).symm)
  have hFT (t : ℝ) : (𝓕 P t * conj (𝓕 Q t)).re = h^2 * G (t/T) := by
    have hdiv : h*t = t/T := by dsimp [h]; ring
    have hmul : T*(t/T) = t := by field_simp
    have common (d A B : ℂ) : (d*A*conj (d*B)).re = ‖d‖^2 * (A*conj B).re := by
      rw [map_mul, mul_mul_mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [show P = singleWindow W h hh a ξ from rfl, show Q = singleWindow W h hh b ζ from rfl,
      singleWindow_fourier, singleWindow_fourier, common]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, G, hdiv, hmul,
      mul_assoc]
  have hdil : (∫ t : ℝ, G (t/T)) = T * ∫ y : ℝ, G y := by
    simpa only [abs_of_pos hT, smul_eq_mul] using Measure.integral_comp_div G T
  change T * (∫ x : ℝ, (a * W ((x-ξ)/h) * conj (b * W ((x-ζ)/h))).re) = ∫ y : ℝ, G y
  calc
    _ = T * (∫ x : ℝ, (P x * conj (Q x)).re) := by simp only [P, Q, singleWindow_apply]
    _ = T * (∫ t : ℝ, (𝓕 P t * conj (𝓕 Q t)).re) := by rw [hparseval]
    _ = T * (h^2 * (T * ∫ y : ℝ, G y)) := by simp only [hFT, integral_const_mul, hdil]
    _ = _ := by dsimp only [h]; field_simp

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.ratio_window_plancherel
#print axioms LiLiuRemoteSelberg.ratio_cross_window_integrable
#print axioms LiLiuRemoteSelberg.ratio_cross_fourier_integrable
#print axioms LiLiuRemoteSelberg.ratio_window_cross_plancherel

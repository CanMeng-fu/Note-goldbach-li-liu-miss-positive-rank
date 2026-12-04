import LiLiuFrozenConstants
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Polynomial MeasureTheory

namespace LiLiuPositiveRank

private def b (u : ℝ) : ℝ := u*(1-u)
private def z (u : ℝ) : ℝ := (b u)⁻¹

private theorem glue_eq (u : ℝ) : expNegInvGlue (b u) = mirrorProfile u := by
  by_cases hu : 0 < u ∧ u < 1
  · have h := mul_pos hu.1 (sub_pos.mpr hu.2)
    simp [b,mirrorProfile,expNegInvGlue,hu,h.not_ge,neg_div,one_div]
  · have hnp : u*(1-u) ≤ 0 := by
      by_cases h : 0 < u
      · exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (le_of_not_gt (fun h' => hu ⟨h,h'⟩)))
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (by linarith)
    simp [b,mirrorProfile,hu,expNegInvGlue.zero_of_nonpos hnp]

private def weighted (p : ℝ[X]) (u : ℝ) : ℝ :=
  p.eval (z u)*expNegInvGlue (b u)

private theorem weighted_smooth (p : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (weighted p) :=
  (expNegInvGlue.contDiff_polynomial_eval_inv_mul p).comp
    (show ContDiff ℝ _ b by unfold b; fun_prop)

private theorem weighted_deriv (p : ℝ[X]) (u : ℝ) :
    HasDerivAt (weighted p) ((z u)^2*(p.eval (z u)-p.derivative.eval (z u))*
      mirrorProfile u*(1-2*u)) u := by
  have hd : HasDerivAt b (1-2*u) u := by
    unfold b
    convert (hasDerivAt_id u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)) using 1 <;> first | rfl | (dsimp; ring)
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p (b u)).comp u hd
  change HasDerivAt (fun x => p.eval (z x)*expNegInvGlue (b x)) _ u
  simpa only [Function.comp_def,z,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_sub,glue_eq] using h

private def P : ℝ[X] := X^2+X+C (11/4)
private def primitive (u : ℝ) : ℝ := ((1-2*u)/2 * weighted P u)*mirrorProfile u

/-- The derivative formula holds on the whole line, with the smooth extension at each endpoint. -/
theorem mirror_profile_hasDerivAt (u : ℝ) :
    HasDerivAt mirrorProfile (((u*(1-u))⁻¹)^2*mirrorProfile u*(1-2*u)) u := by
  have one : weighted 1 = mirrorProfile := by funext v; simp [weighted, glue_eq]
  simpa [one, z, b] using weighted_deriv 1 u

set_option maxHeartbeats 1000000 in
theorem mirror_profile_energy_upper :
    (∫ u : ℝ, deriv mirrorProfile u^2) ≤ (91/4)*(∫ u : ℝ, mirrorProfile u^2) := by
  have hρ (u : ℝ) : HasDerivAt mirrorProfile ((z u)^2*mirrorProfile u*(1-2*u)) u :=
    mirror_profile_hasDerivAt u
  have hw (u : ℝ) : weighted P u = ((z u)^2+z u+11/4)*mirrorProfile u := by
    simp [weighted,P,glue_eq]
  have hP (u : ℝ) : HasDerivAt (weighted P)
      ((z u)^2*((z u)^2+z u+11/4-(2*z u+1))*mirrorProfile u*(1-2*u)) u := by
    convert weighted_deriv P u using 1
    simp [P]
    ring_nf
    simp
  have deriv_identity (u : ℝ) : deriv primitive u =
      (deriv mirrorProfile u)^2 + (5/4)*((z u-4)*mirrorProfile u)^2 - (91/4)*mirrorProfile u^2 := by
    have hlin : HasDerivAt (fun u : ℝ => (1-2*u)/2) (-1) u := by
      convert (((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).const_mul 2)).div_const 2) using 1
      <;> norm_num
    rw [show deriv primitive u = _ from ((hlin.mul (hP u)).mul (hρ u)).deriv, (hρ u).deriv]
    simp only [Pi.mul_apply, hw]
    by_cases h : b u = 0
    · have hu : mirrorProfile u = 0 := by rw [← glue_eq,h,expNegInvGlue.zero]
      simp [hu]
    · have rel : (1-2*u)^2 * z u - z u + 4 = 0 := by
        unfold z
        field_simp [h]
        unfold b
        ring
      linear_combination (9/4 * z u * (mirrorProfile u)^2) * rel
  have smooth : ContDiff ℝ (⊤ : ℕ∞) primitive := by
    exact ((show ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (1-2*u)/2) by fun_prop).mul
      (weighted_smooth P)).mul mirror_smooth
  have compact : HasCompactSupport primitive := by
    apply HasCompactSupport.intro (K := Set.Icc (0:ℝ) 1) isCompact_Icc
    intro u hu
    have out : ¬(0 < u ∧ u < 1) := fun h => hu ⟨h.1.le,h.2.le⟩
    simp [primitive,mirrorProfile,out]
  have integrableD : Integrable (deriv primitive) :=
    (smooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport compact.deriv
  have zero : (∫ u : ℝ, deriv primitive u) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun u => (smooth.differentiable (by simp) u).hasDerivAt) integrableD
      (smooth.continuous.integrable_of_hasCompactSupport compact)
  have im : Integrable (fun u : ℝ => mirrorProfile u^2) :=
    (mirror_smooth.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using (mirror_compact.mul_right (f' := mirrorProfile)))
  have ider : Integrable (fun u : ℝ => deriv mirrorProfile u^2) :=
    ((mirror_smooth.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using (mirror_compact.deriv.mul_right (f' := deriv mirrorProfile)))
  have le := integral_mono ider (integrableD.add (im.const_mul (91/4))) (fun u => by
    change deriv mirrorProfile u^2 ≤ deriv primitive u + (91/4)*mirrorProfile u^2
    rw [deriv_identity]
    nlinarith [sq_nonneg ((z u-4)*mirrorProfile u)])
  simpa only [integral_add integrableD (im.const_mul (91/4)), integral_const_mul, zero, zero_add,
    Pi.add_apply] using le

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.mirror_profile_energy_upper

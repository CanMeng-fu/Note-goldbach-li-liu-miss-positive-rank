import RemoteSelbergBandWeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Complex Set MeasureTheory

namespace LiLiuRemoteSelberg

/-- The substitution v = exp (L*u) absorbs the inverse power of v. -/
theorem bandWeight_integral_exp {L : ℝ} (hL : 0 < L) (q : ℂ) (a b : ℝ) :
    (∫ v in Real.exp (L*a)..Real.exp (L*b), bandWeight (q/(L:ℂ)) v) =
      (L:ℂ)^2 * ∫ u in a..b, (u:ℂ)*Complex.exp (-q*(u:ℂ)) := by
  let v := fun u : ℝ => Real.exp (L*u)
  let dv := fun u : ℝ => Real.exp (L*u)*L
  have hv (u : ℝ) : HasDerivAt v (dv u) u := by
    simpa [v,dv] using ((hasDerivAt_id u).const_mul L).exp
  have hsub := intervalIntegral.integral_deriv_smul_comp'
    (a:=a) (b:=b) (g:=bandWeight (q/(L:ℂ))) (fun u _ => hv u)
    (show ContinuousOn dv (uIcc a b) by dsimp [dv]; fun_prop)
    (show ContinuousOn (bandWeight (q/(L:ℂ))) (v '' uIcc a b) by
      rintro _ ⟨u, _, rfl⟩
      exact (bandWeight_hasDerivAt _ (Real.exp_pos _)).continuousAt.continuousWithinAt)
  change (∫ x in v a..v b, bandWeight (q/(L:ℂ)) x) = _
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  have hvp : 0 < Real.exp (L*u) := Real.exp_pos _
  have hvc : ((Real.exp (L*u):ℝ):ℂ) ≠ 0 := by exact_mod_cast hvp.ne'
  have hLc : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  change dv u • bandWeight (q/(L:ℂ)) (v u) = _
  rw [Complex.real_smul, bandWeight]
  dsimp [v, dv]
  rw [Complex.cpow_def_of_ne_zero hvc, ← Complex.ofReal_log hvp.le, Real.log_exp,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]
  have he : (L:ℂ)*u + (L*u)*(-1-q/L) = -q*u := by field_simp; ring
  calc
    _ = (L:ℂ)^2 * ((u:ℂ) * (Complex.exp (L*u) * Complex.exp ((L*u)*(-1-q/L)))) := by ring
    _ = _ := by rw [← Complex.exp_add, he]

theorem bandWeight_integral_scale {L c : ℝ} (hL : 0 < L) (_hc : 0 < c) (d : ℝ) :
    (∫ v in Real.exp (L/c)..Real.exp (2*L/c),
      bandWeight ((2*(c:ℂ)+Complex.I*(d:ℂ))/(L:ℂ)) v) =
      (L:ℂ)^2 * ∫ u in 1/c..2/c, (u:ℂ)*Complex.exp (-(2*(c:ℂ)+Complex.I*(d:ℂ))*(u:ℂ)) := by
  simpa only [mul_div_assoc', mul_one, mul_comm L 2] using
    bandWeight_integral_exp hL (2*(c:ℂ)+Complex.I*(d:ℂ)) (1/c) (2/c)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.bandWeight_integral_exp
#print axioms LiLiuRemoteSelberg.bandWeight_integral_scale

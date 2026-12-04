import RemotePeriodGram
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Finset MeasureTheory Complex
open scoped ComplexConjugate

namespace LiLiuRemotePeriod

/-- One logarithmic period contained in the unweighted part of the short
prime polynomial gives a positive Gram lower bound independent of dimension. -/
theorem selberg_band_period {ι : Type*} (S : Finset ι) (freq : ι → ℤ)
    (hf : Function.Injective freq) (x : ι → ℂ) {c : ℝ} (hc : 0 < c) :
    (Real.exp (-4)/c^2)*(∑ j ∈ S, ‖x j‖^2) ≤
      ∫ u in (1/c)..(2/c), (u*Real.exp (-2*c*u)) *
        ‖∑ j ∈ S, x j * Complex.exp (-2*(Real.pi:ℂ)*I*freq j*u/((1/c:ℝ):ℂ))‖^2 := by
  let h := 1/c
  have hh : 0 < h := by dsimp [h]; positivity
  let F (u : ℝ) := ∑ j ∈ S, x j * Complex.exp (-2*(Real.pi:ℂ)*I*freq j*u/(h:ℂ))
  have hF : Continuous F := by unfold F; fun_prop
  have he := integral_period_gram S freq hf x h h hh
  change (∫ u in h..h+h, ‖F u‖^2) = _ at he
  have hr : 2/c = h+h := by dsimp [h]; ring
  rw [hr]
  change _ ≤ ∫ u in h..h+h, (u*Real.exp (-2*c*u))*‖F u‖^2
  calc
    _ = (h*Real.exp (-4))*(h*∑ j ∈ S, ‖x j‖^2) := by dsimp [h]; ring
    _ = ∫ u in h..h+h, (h*Real.exp (-4))*‖F u‖^2 := by
      rw [intervalIntegral.integral_const_mul, he]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul (hF.norm.pow 2)).intervalIntegrable ..)
        ((show Continuous (fun u : ℝ => (u*Real.exp (-2*c*u))*‖F u‖^2) by fun_prop).intervalIntegrable ..)
      intro u hu
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hu' := (le_div_iff₀ hc).mp (hu.2.trans_eq hr.symm)
      exact mul_le_mul hu.1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (hh.le.trans hu.1)

end LiLiuRemotePeriod

#print axioms LiLiuRemotePeriod.selberg_band_period

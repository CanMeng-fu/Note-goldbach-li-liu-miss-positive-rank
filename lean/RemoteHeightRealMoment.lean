import RemoteHeightWindow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Finset MeasureTheory

namespace LiLiuRemoteSelberg

theorem real_window_sum {ι : Type*} (S : Finset ι) (b : ι → ℂ) (w : ι → ℝ)
    {T : ℝ} (hT : 0 < T) :
    (∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T, ∑ x ∈ S, (b x * heightPhase (w x) (u-v)).re) =
      T^2 * (∑ x ∈ S, (b x).re * ‖heightWindow T (w x)‖^2) := by
  let F (x : ι) (u v : ℝ) := b x * heightPhase (w x) (u-v)
  have hF (x : ι) (u : ℝ) : Continuous (F x u) := by
    dsimp [F, heightPhase]
    fun_prop
  have hJ (x : ι) : Continuous (fun u => ∫ v in (0 : ℝ)..T, F x u v) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [F, heightPhase]
    fun_prop
  have hinner (u : ℝ) :
      (∫ v in (0 : ℝ)..T, ∑ x ∈ S, (F x u v).re) =
        ∑ x ∈ S, (∫ v in (0 : ℝ)..T, F x u v).re := by
    rw [intervalIntegral.integral_finsetSum (s := S) (f := fun x v => (F x u v).re)
      (fun x _ => (Complex.continuous_re.comp (hF x u)).intervalIntegrable _ _)]
    exact sum_congr rfl fun x _ => intervalIntegral.intervalIntegral_re ((hF x u).intervalIntegrable ..)
  change (∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T, ∑ x ∈ S, (F x u v).re) = _
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum (s := S)
    (f := fun x u => (∫ v in (0 : ℝ)..T, F x u v).re)
    (fun x _ => (Complex.continuous_re.comp (hJ x)).intervalIntegrable _ _), mul_sum]
  apply sum_congr rfl fun x _ => ?_
  have heq : (∫ u in (0 : ℝ)..T, (∫ v in (0 : ℝ)..T, F x u v).re) =
      (∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T, F x u v).re :=
    intervalIntegral.intervalIntegral_re ((hJ x).intervalIntegrable ..)
  rw [heq]
  simp only [F, intervalIntegral.integral_const_mul, heightWindow_double_integral hT,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.real_window_sum

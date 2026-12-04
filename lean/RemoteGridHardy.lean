import RemotePeriodGram
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Finset Filter
open scoped Topology

namespace LiLiuRemotePeriod

/-- One-sided exponentially weighted energy of a grid trigonometric polynomial. -/
theorem integral_exp_neg_grid_le {r : ℕ} (z : Fin r → ℂ) {h b : ℝ} (hh : 0 < h) (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, Real.exp (-b*t) * ‖∑ j : Fin r, z j *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) * t / h)‖^2) ≤
      h / (1 - Real.exp (-b*h)) * ∑ j, ‖z j‖^2 := by
  let F := fun t : ℝ => ∑ j : Fin r, z j *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) * t / h)
  let G := fun t : ℝ => Real.exp (-b*t) * ‖F t‖^2
  let q := Real.exp (-b*h)
  let E := ∑ j, ‖z j‖^2
  change (∫ t in Ioi 0, G t) ≤ h / (1-q) * E
  have hF : Continuous F := by unfold F; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hFb (t : ℝ) : ‖F t‖ ≤ ∑ j, ‖z j‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    have him : -2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) * t / h =
        ((-2 * Real.pi * j.val * t / h : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [him, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hgi : IntegrableOn G (Ioi 0) := by
    have h := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).mul_const ((∑ j, ‖z j‖)^2)
    apply h.mono' hG.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    change ‖Real.exp (-b*t) * ‖F t‖^2‖ ≤ Real.exp (-b*t) * (∑ j, ‖z j‖)^2
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFb t) 2) (Real.exp_pos _).le
  have period (a : ℝ) : (∫ t in a..a+h, ‖F t‖^2) = h * E := by
    simpa [F,E] using integral_period_gram univ (fun j : Fin r => (j.val : ℤ))
      (by
        intro i j hij
        change (i.val : ℤ) = (j.val : ℤ) at hij
        exact Fin.ext (by exact_mod_cast hij)) z a h hh
  have band (m : ℕ) : (∫ t in (m:ℝ)*h..((m+1:ℕ):ℝ)*h, G t) ≤ q^m * (h*E) := by
    rw [Nat.cast_add_one, add_mul, one_mul, ← period ((m:ℝ)*h), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hG.intervalIntegrable ..)
      ((by fun_prop : Continuous (fun t => q^m * ‖F t‖^2)).intervalIntegrable ..)
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left ht.1 hb.le]
  have hcut (M : ℕ) : (∫ t in (0:ℝ)..(M:ℝ)*h, G t) ≤ h/(1-q)*E := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := fun m : ℕ => (m:ℝ)*h)
      (f := G) (n := M) (fun _ _ => hG.intervalIntegrable ..)
    simp only [Nat.cast_zero, zero_mul] at hsum
    rw [← hsum]
    calc
      _ ≤ ∑ m ∈ range M, q^m*(h*E) := sum_le_sum fun m _ => band m
      _ = (∑ m ∈ range M, q^m)*(h*E) := (sum_mul ..).symm
      _ ≤ (∑' m : ℕ, q^m)*(h*E) := mul_le_mul_of_nonneg_right
        ((summable_geometric_of_lt_one hq.le hq1).sum_le_tsum _ (fun m _ => pow_nonneg hq.le m))
        (mul_nonneg hh.le hE)
      _ = _ := by rw [tsum_geometric_of_lt_one hq.le hq1]; ring
  exact le_of_tendsto' (intervalIntegral_tendsto_integral_Ioi 0 hgi
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const' hh)) hcut

end LiLiuRemotePeriod

#print axioms LiLiuRemotePeriod.integral_exp_neg_grid_le

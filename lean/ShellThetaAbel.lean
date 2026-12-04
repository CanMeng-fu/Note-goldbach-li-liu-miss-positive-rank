import Mathlib

namespace LiLiuPositiveRank

open Finset MeasureTheory Set

/-- Transfer a uniform Chebyshev error on a shell to a prime-log-weighted
sum. The endpoints vanish, so the error costs only the variation of the test. -/
theorem shell_theta_abel {A B : ℕ} (_hA : 2 ≤ A) (hAB : A ≤ B)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (fa : f A = 0) (fb : f B = 0)
    {E : ℝ} (hE : ∀ t ∈ Set.Icc (A : ℝ) B, |Chebyshev.theta t - t| ≤ E) :
    |(∑ n ∈ Finset.Ioc A B, (if n.Prime then Real.log (n : ℝ) else 0) * f n) -
        ∫ t in (A : ℝ)..B, f t| ≤ E * ∫ t in (A : ℝ)..B, |deriv f t| := by
  let c : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
  have prefixSum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have ab : (A : ℝ) ≤ B := Nat.cast_le.mpr hAB
  have df := hf.differentiable (by norm_num)
  have cd := hf.continuous_deriv (by norm_num)
  have hd : IntegrableOn (deriv f) (Set.Icc (A : ℝ) B) :=
    cd.continuousOn.integrableOn_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul' c (f := f) hAB (fun t _ => df t) hd
  simp only [fb, fa, zero_mul, sub_self, zero_sub, prefixSum] at hab
  rw [← intervalIntegral.integral_of_le ab] at hab
  have hid := intervalIntegral.integral_deriv_mul_eq_sub
    (a := (A : ℝ)) (b := (B : ℝ)) (u := f) (u' := deriv f)
    (v := fun x : ℝ => x) (v' := fun _ => (1:ℝ))
    (fun t _ => (df t).hasDerivAt) (fun t _ => hasDerivAt_id t)
    (cd.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
  simp only [fa, fb, zero_mul, sub_self, mul_one] at hid
  have hlin : IntervalIntegrable (fun t : ℝ => deriv f t * t) volume A B :=
    (cd.mul continuous_id).intervalIntegrable ..
  rw [intervalIntegral.integral_add hlin (hf.continuous.intervalIntegrable ..)] at hid
  have htheta : IntervalIntegrable (fun t : ℝ => deriv f t * Chebyshev.theta t) volume A B := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ab).mpr
    simpa only [prefixSum] using (integrableOn_mul_sum_Icc c (m := 0) (Nat.cast_nonneg A) hd)
  have eq : (∑ n ∈ Finset.Ioc A B, c n * f n) - (∫ t in (A:ℝ)..B, f t) =
      ∫ t in (A:ℝ)..B, deriv f t * (t - Chebyshev.theta t) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hlin htheta]
    simpa only [mul_comm (c _) (f _)] using (show
      (∑ n ∈ Finset.Ioc A B, f n * c n) - (∫ t in (A:ℝ)..B, f t) =
        (∫ t in (A:ℝ)..B, deriv f t * t) -
          (∫ t in (A:ℝ)..B, deriv f t * Chebyshev.theta t) by linarith only [hab,hid])
  change |(∑ n ∈ Finset.Ioc A B, c n * f n) - _| ≤ _
  rw [eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le ab
  · filter_upwards with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_sub_comm t, mul_comm E]
    exact mul_le_mul_of_nonneg_left (hE t ⟨ht.1.le,ht.2⟩) (abs_nonneg _)
  · exact (continuous_const.mul cd.abs).intervalIntegrable ..

#print axioms shell_theta_abel

end LiLiuPositiveRank

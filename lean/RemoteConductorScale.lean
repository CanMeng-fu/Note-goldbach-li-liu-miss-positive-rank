import Mathlib.NumberTheory.Chebyshev

open Filter Finset Asymptotics
open scoped Topology

namespace LiLiuRemoteConductor

private theorem sum_log_primeFactors_le (N : ℕ) (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < p :=
    (Nat.prime_of_mem_primeFactors h).pos
  have hprod : 0 < ∏ p ∈ N.primeFactors, p := Finset.prod_pos hp
  have hle := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have h := Real.log_le_log (by exact_mod_cast hprod : (0 : ℝ) < (↑(∏ p ∈ N.primeFactors, p) : ℝ))
    (by exact_mod_cast hle : (↑(∏ p ∈ N.primeFactors, p) : ℝ) ≤ N)
  rwa [Nat.cast_prod, Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne')] at h

/-- Any weight tending to zero gives a sublogarithmic sum over the distinct prime
divisors of the conductor. The weight may take either sign. -/
theorem primeFactors_log_weight_isLittleO (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    (fun N : ℕ => ∑ p ∈ N.primeFactors, Real.log p * a p) =o[atTop]
      (fun N : ℕ => Real.log N) := by
  apply IsLittleO.of_bound
  intro ε he
  have half : 0 < ε / 2 := half_pos he
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ha (ε / 2) half))
  let weight := fun p : ℕ => Real.log p * ‖a p‖
  let C := ∑ p ∈ range K, weight p
  have hn (p : ℕ) : 0 ≤ weight p := mul_nonneg (Real.log_natCast_nonneg _) (norm_nonneg _)
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hL.eventually_ge_atTop (C / (ε / 2))] with N hN hlarge
  change C / (ε / 2) ≤ Real.log N at hlarge
  have hsmall : ∑ p ∈ N.primeFactors.filter (· < K), weight p ≤ C := by
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
      (fun p _ _ => hn p)
  have hbig : ∑ p ∈ N.primeFactors.filter (fun p => ¬ p < K), weight p ≤
      (∑ p ∈ N.primeFactors, Real.log p) * (ε / 2) := by
    rw [sum_mul]
    refine (sum_le_sum (g := fun p : ℕ => Real.log p * (ε / 2)) (fun p hp => ?_)).trans ?_
    · have hv : ‖a p‖ ≤ ε / 2 := by
        simpa [dist_zero_right] using (hK p (le_of_not_gt (mem_filter.mp hp).2)).le
      exact mul_le_mul_of_nonneg_left hv (Real.log_natCast_nonneg _)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
        mul_nonneg (Real.log_natCast_nonneg p) half.le)
  calc
    ‖∑ p ∈ N.primeFactors, Real.log p * a p‖ ≤ ∑ p ∈ N.primeFactors, weight p := by
      simpa [weight, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
        using norm_sum_le N.primeFactors (fun p : ℕ => Real.log p * a p)
    _ ≤ C + Real.log N * (ε / 2) := by
      rw [← sum_filter_add_sum_filter_not N.primeFactors (· < K) weight]
      exact add_le_add hsmall (hbig.trans (mul_le_mul_of_nonneg_right
        (sum_log_primeFactors_le N hN) half.le))
    _ ≤ ε * ‖Real.log N‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
      linarith only [(div_le_iff₀ half).mp hlarge]

theorem primeFactors_log_inv_sub_one_isLittleO :
    (fun N : ℕ => ∑ p ∈ N.primeFactors, Real.log p * (1 / ((p : ℝ) - 1))) =o[atTop]
      (fun N : ℕ => Real.log N) := by
  apply primeFactors_log_weight_isLittleO
  have h : Tendsto (fun p : ℕ => (p : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  exact h.inv_tendsto_atTop.congr (fun p => by simp [Pi.inv_apply, one_div])

theorem primeFactors_log_mul_log_div_isLittleO :
    (fun N : ℕ => ∑ p ∈ N.primeFactors, Real.log p * (Real.log p / (p : ℝ))) =o[atTop]
      (fun N : ℕ => Real.log N) := by
  exact primeFactors_log_weight_isLittleO _ (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))

end LiLiuRemoteConductor

#print axioms LiLiuRemoteConductor.primeFactors_log_weight_isLittleO
#print axioms LiLiuRemoteConductor.primeFactors_log_inv_sub_one_isLittleO
#print axioms LiLiuRemoteConductor.primeFactors_log_mul_log_div_isLittleO

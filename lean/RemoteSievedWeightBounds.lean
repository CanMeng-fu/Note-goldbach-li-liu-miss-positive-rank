import FrozenSievedProductRank

noncomputable section

namespace LiLiuRemoteSelberg

/-- The outer cutoff removes the whole lower hyperbola before the
complementary ramp is used, including when either index is zero. -/
theorem sieved_weight_mem {N : ℕ} {δ ρ : ℝ} (hL : 1 ≤ Real.log N)
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (p q : ℕ) :
    0 ≤ sievedProductWeight N δ ρ p q ∧ sievedProductWeight N δ ρ p q ≤ 1 := by
  have hden : 1 ≤ (1 + Real.log N)^5 := one_le_pow₀ (by linarith)
  have hlo : hyperbolaCutoff N ≤ (N : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (div_le_self (Nat.cast_nonneg N) hden) 2
  have hhi : (N : ℝ)^2 ≤ sievedProductCutoff N ρ := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg N) _ 2
    exact le_mul_of_one_le_right (Nat.cast_nonneg N) (Real.one_le_rpow hL hρ)
  unfold sievedProductWeight
  by_cases h : (p : ℝ)*q ≤ sievedProductCutoff N ρ
  · simp [h]
  · have hpq : ¬(p : ℝ)*q ≤ hyperbolaCutoff N := fun hh => h ((hh.trans hlo).trans hhi)
    rw [ite_eq_right h, productWindowWeight, ite_eq_right hpq, sub_zero]
    obtain ⟨h₀,h₁⟩ := productRamp_mem (b := 2+δ/2) (y := logProduct (Real.log N) p q) (half_pos hδ)
    exact ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sieved_weight_mem

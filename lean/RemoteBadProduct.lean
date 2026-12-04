import Mathlib

noncomputable section

open Complex Finset

namespace LiLiuRemoteBaseline

def badRatio (N : ℕ) (w : ℂ) : ℂ :=
  ∏ p ∈ N.primeFactors, (1 + (1 - (p : ℂ)^(-w)) / ((p : ℂ)-1))

theorem finite_bad_product_eq (N : ℕ) (w : ℂ) :
    (∏ p ∈ N.primeFactors, (1 - (p : ℂ)^(-1-w))) =
      (∏ p ∈ N.primeFactors, (1 - (p : ℂ)^(-1-(0 : ℂ)))) * badRatio N w := by
  rw [badRatio, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have h₀ : (p : ℂ) ≠ 0 := by exact_mod_cast pr.ne_zero
  have h₁ : (p : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast pr.ne_one)
  rw [sub_zero, show (-1-w : ℂ) = -1+(-w) by ring, Complex.cpow_add _ _ h₀, Complex.cpow_neg_one]
  field_simp [h₀,h₁]
  ring

/-- Uniform in the closed right half-plane, also for a positive composite base. -/
theorem norm_one_sub_natCast_cpow_neg_le {p : ℕ} (hp : 0 < p) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖1 - (p : ℂ)^(-w)‖ ≤ 2*‖w‖*Real.log p := by
  have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let v : ℂ := (Real.log p : ℂ) * (-w)
  have hnorm : ‖v‖ = ‖w‖ * Real.log p := by
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_natCast_nonneg p), norm_neg, mul_comm]
  have hre : v.re ≤ 0 := by
    simp only [v, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.log_natCast_nonneg p) (neg_nonpos.mpr hw)
  rw [Complex.cpow_def_of_ne_zero hp₀, ← Complex.natCast_log]
  change ‖1 - Complex.exp v‖ ≤ _
  by_cases hsmall : ‖v‖ ≤ 1
  · rw [norm_sub_rev]
    exact (Complex.norm_exp_sub_one_le hsmall).trans_eq (by rw [hnorm]; ring)
  · have he : ‖Complex.exp v‖ ≤ 1 := by simpa [Complex.norm_exp] using Real.exp_le_one_iff.mpr hre
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp v‖ := norm_sub_le _ _
      _ ≤ 2 := by simp only [norm_one]; linarith
      _ ≤ _ := by rw [hnorm] at hsmall; linarith

theorem norm_badRatio_sub_one_le (N : ℕ) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖badRatio N w - 1‖ ≤ Real.exp
      (2*‖w‖ * ∑ p ∈ N.primeFactors, Real.log p / ((p : ℝ)-1)) - 1 := by
  apply (N.primeFactors.norm_prod_one_add_sub_one_le
    (fun p : ℕ => (1 - (p : ℂ)^(-w)) / ((p : ℂ)-1))).trans
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have hpos : (1 : ℝ) < p := by exact_mod_cast pr.one_lt
  have hn : ‖(p : ℂ)-1‖ = (p : ℝ)-1 := by
    rw [show (p : ℂ)-1 = (((p : ℝ)-1 : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hpos)]
  rw [norm_div, hn, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (norm_one_sub_natCast_cpow_neg_le pr.pos hw) (sub_nonneg.mpr hpos.le)

end LiLiuRemoteBaseline

#print axioms LiLiuRemoteBaseline.finite_bad_product_eq
#print axioms LiLiuRemoteBaseline.norm_one_sub_natCast_cpow_neg_le
#print axioms LiLiuRemoteBaseline.norm_badRatio_sub_one_le

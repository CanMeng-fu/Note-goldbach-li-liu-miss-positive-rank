import Mathlib

namespace LiLiuPositiveRank

open Finset MeasureTheory

noncomputable def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1

noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, twinFactor p) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)

/-- The product and its factors match the all-natural-index version of the
frozen statement, including composite integers and the prime two. -/
theorem frozen_product_and_floor : Multipliable twinFactor ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ N, σ₀ ≤ singularSeries N := by
  have hpos (p : ℕ) : 0 < twinFactor p := by
    unfold twinFactor
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have hx : 1 < ((p : ℝ)-1)^2 := by nlinarith
      exact sub_pos.mpr ((div_lt_one (by positivity : 0 < ((p : ℝ)-1)^2)).2 hx)
    · norm_num
  have hsum : Summable (fun p : ℕ => twinFactor p - 1) := by
    have hs := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
    apply hs.of_norm_bounded
    intro p
    unfold twinFactor
    split_ifs with hp
    · have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
      have hd : 0 < (p : ℝ)-1 := by linarith
      have hden : 0 < ((p : ℝ)-1)^2 := sq_pos_of_pos hd
      have hp0 : 0 < (p : ℝ)^2 := by positivity
      simp only [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ 1/((p : ℝ)-1)^2)]
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hden hp0]
      nlinarith [mul_nonneg (by linarith : 0 ≤ (p : ℝ)-2) (by linarith : 0 ≤ 3*(p : ℝ)-2)]
    · simp
  have hlog : Summable (fun p => Real.log (twinFactor p)) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hsum
  have hprod : 0 < ∏' p : ℕ, twinFactor p := by
    rw [← Real.rexp_tsum_eq_tprod hpos hlog]
    positivity
  refine ⟨Real.multipliable_of_summable_log hpos hlog, 2 * ∏' p : ℕ, twinFactor p,
    by positivity, ?_⟩
  intro N
  unfold singularSeries
  apply le_mul_of_one_le_right (by positivity)
  apply Finset.one_le_prod₀
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (one_le_div (by linarith)).2 (by linarith)

noncomputable def mirrorProfile (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then Real.exp (-1 / (u*(1-u))) else 0

/-- Positivity and integrability of the exact mass used to normalize the tests. -/
theorem mirror_mass_pos : 0 < ∫ u : ℝ, mirrorProfile u ^ 2 := by
  have hmeas : Measurable mirrorProfile := by
    unfold mirrorProfile
    exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
  have hbound (u : ℝ) : mirrorProfile u ^ 2 ≤ 1 := by
    unfold mirrorProfile
    split_ifs with hu
    · have h : Real.exp (-1/(u*(1-u))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)))
      nlinarith [Real.exp_pos (-1/(u*(1-u)))]
    · norm_num
  have hint : Integrable (fun u : ℝ => mirrorProfile u ^ 2) := by
    have hg : Integrable ((Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))) :=
      (integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator measurableSet_Ioo
    apply hg.mono' (hmeas.pow_const 2).aestronglyMeasurable
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simpa [Set.indicator_of_mem hu] using hbound u
    · simp [mirrorProfile, show ¬(0 < u ∧ u < 1) from hu]
  apply (integral_pos_iff_support_of_nonneg (fun u => sq_nonneg _) hint).2
  have hs : Function.support (fun u : ℝ => mirrorProfile u ^ 2) = Set.Ioo 0 1 := by
    ext u
    by_cases hu : 0 < u ∧ u < 1 <;> simp [Function.mem_support, mirrorProfile, hu, Set.mem_Ioo]
  rw [hs, Real.volume_Ioo]
  norm_num

theorem mirror_smooth : ContDiff ℝ (⊤ : ℕ∞) mirrorProfile := by
  have heq : mirrorProfile = fun u : ℝ => expNegInvGlue (u*(1-u)) := by
    funext u
    by_cases hu : 0 < u ∧ u < 1
    · have hp := mul_pos hu.1 (sub_pos.mpr hu.2)
      simp [mirrorProfile, expNegInvGlue, hu, hp.not_ge, neg_div, one_div]
    · have hnp : u*(1-u) ≤ 0 := by
        by_cases h : 0 < u
        · have hu' : 1 ≤ u := le_of_not_gt (fun h' => hu ⟨h, h'⟩)
          exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr hu')
        · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (by linarith)
      simp [mirrorProfile, expNegInvGlue, hu, hnp]
  rw [heq]
  exact expNegInvGlue.contDiff.comp (by fun_prop)

theorem mirror_compact : HasCompactSupport mirrorProfile := by
  apply HasCompactSupport.intro (K := Set.Icc (0 : ℝ) 1) isCompact_Icc
  intro u hu
  have hout : ¬ (0 < u ∧ u < 1) := fun h => hu ⟨h.1.le, h.2.le⟩
  simp [mirrorProfile, hout]

theorem mirror_energy_pos : 0 < ∫ u : ℝ, deriv mirrorProfile u ^ 2 := by
  have hdc := mirror_smooth.continuous_deriv (by simp)
  obtain ⟨c, _, hder⟩ := exists_deriv_eq_slope mirrorProfile
    (show (0 : ℝ) < 1/2 by norm_num) mirror_smooth.continuous.continuousOn
    (mirror_smooth.differentiable (by simp)).differentiableOn
  have hc : 0 < deriv mirrorProfile c := by
    rw [hder]
    norm_num [mirrorProfile]
    positivity
  apply (hdc.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := c)
  · simpa only [sq] using
      (mirror_compact.deriv.mul_right (f' := deriv mirrorProfile))
  · exact fun u => sq_nonneg _
  · exact (sq_pos_of_pos hc).ne'

end LiLiuPositiveRank

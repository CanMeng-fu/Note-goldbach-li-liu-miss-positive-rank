import RemoteBaselineDerivative
import Mathlib

noncomputable section
open Complex ConditionalGoldbach Filter Finset
open scoped Topology
namespace LiLiuRemoteBaseline

private def goodError (N p : ℕ) (w : ℂ) : ℂ :=
  if p.Prime ∧ 2 < p ∧ ¬p ∣ N then -((1-(p:ℂ)^(-w))/((p:ℂ)-1))^2 else 0

def goodRatio (N : ℕ) (w : ℂ) := ∏' p, (1+goodError N p w)

private lemma good_local_ratio (N p : ℕ) (w : ℂ) :
    1+baselineEulerTerm N p w =
      (1+baselineEulerTerm N p 0)*(1+goodError N p w) := by
  rw [baselineEulerTerm_eq,baselineEulerTerm_eq]
  unfold goodError
  split_ifs with h
  · have h0 : (p:ℂ) ≠ 0 := by exact_mod_cast h.1.ne_zero
    have h1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.1.ne_one)
    have h2 : (p:ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt h.2.1)
    rw [show -2*w = -w + -w by ring,Complex.cpow_add _ _ h0]
    simp only [neg_zero,mul_zero,cpow_zero,mul_one]
    field_simp
    ring
  · simp

private def logSquareWeight (p : ℕ) := (Real.log p)^2/(p:ℝ)^2

private lemma summable_logSquareWeight : Summable logSquareWeight := by
  have h := LSeriesSummable_logMul_of_lt_re (f := LSeries.logMul 1) (s := (2:ℂ)) (by
    rw [LSeries.abscissaOfAbsConv_logMul,LSeries.abscissaOfAbsConv_one,← EReal.coe_one]
    exact_mod_cast (by norm_num : (1:ℝ)<(2:ℝ)))
  apply h.norm.congr
  intro p
  by_cases hp : p=0
  · simp [hp,LSeries.term,logSquareWeight]
  · simp [logSquareWeight,hp,LSeries.logMul,← Complex.natCast_log,
      abs_of_nonneg (Real.log_natCast_nonneg _),sq]

def goodRatioConstant : ℝ := 16*∑' p, logSquareWeight p

private lemma good_error_le {N p : ℕ} {w : ℂ}
    (hpow : ∀ p : ℕ, 2 < p → ‖1-(p:ℂ)^(-w)‖ ≤ 2*‖w‖*Real.log p) :
    ‖goodError N p w‖ ≤ (16*‖w‖^2)*logSquareWeight p := by
  unfold goodError logSquareWeight
  split_ifs with h
  · have hp : 2 < (p:ℝ) := by exact_mod_cast h.2.1
    have hp0 : 0 < (p:ℝ) := by linarith
    have hpn : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    rw [norm_neg,norm_pow,norm_div,hpn]
    have hu : ‖1-(p:ℂ)^(-w)‖ / ((p:ℝ)-1) ≤ 4*‖w‖*Real.log p/p := by
      apply (div_le_div_iff₀ (by linarith) hp0).2
      have ht := mul_le_mul_of_nonneg_right (hpow p h.2.1) hp0.le
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg w) (Real.log_natCast_nonneg p))
        (sub_nonneg.mpr hp.le)]
    calc
      _ ≤ (4*‖w‖*Real.log p/p)^2 := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by linarith)) hu 2
      _ = _ := by ring
  · simp only [norm_zero]; positivity

private lemma good_error_summable (N : ℕ) (w : ℂ)
    (hpow : ∀ p : ℕ, 2 < p → ‖1-(p:ℂ)^(-w)‖ ≤ 2*‖w‖*Real.log p) :
    Summable (fun p => ‖goodError N p w‖) :=
  (summable_logSquareWeight.mul_left (16*‖w‖^2)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => good_error_le hpow)

theorem good_product_factor (N : ℕ) (w : ℂ)
    (hpow : ∀ p : ℕ, 2 < p → ‖1-(p:ℂ)^(-w)‖ ≤ 2*‖w‖*Real.log p) :
    (∏' p, (1+baselineEulerTerm N p w)) = (∏' p, (1+baselineEulerTerm N p 0))*goodRatio N w := by
  have h₀ := multipliable_one_add_of_summable (baselineEulerTerm_summable_norm N (w := 0) (by norm_num))
  have hr := multipliable_one_add_of_summable (good_error_summable N w hpow)
  simpa only [← good_local_ratio,goodRatio] using (h₀.hasProd.mul hr.hasProd).tprod_eq

/-- Every good prime is stationary and the quadratic error bound is uniform in N. -/
theorem good_product_bound (N : ℕ) (w : ℂ)
    (hpow : ∀ p : ℕ, 2 < p → ‖1-(p:ℂ)^(-w)‖ ≤ 2*‖w‖*Real.log p) :
    ‖goodRatio N w-1‖ ≤ Real.exp (goodRatioConstant*‖w‖^2)-1 := by
  have hr := (multipliable_one_add_of_summable (good_error_summable N w hpow)).hasProd
  apply le_of_tendsto (hr.sub_const 1 |>.norm)
  filter_upwards with s
  apply (s.norm_prod_one_add_sub_one_le (fun p => goodError N p w)).trans
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ p ∈ s, (16*‖w‖^2)*logSquareWeight p := sum_le_sum (fun _ _ => good_error_le hpow)
    _ = (16*‖w‖^2)*∑ p ∈ s, logSquareWeight p := (mul_sum ..).symm
    _ ≤ (16*‖w‖^2)*∑' p, logSquareWeight p := by
      gcongr
      apply summable_logSquareWeight.sum_le_tsum
      intro p _; unfold logSquareWeight; positivity
    _ = _ := by unfold goodRatioConstant; ring

end LiLiuRemoteBaseline

#print axioms LiLiuRemoteBaseline.good_product_factor
#print axioms LiLiuRemoteBaseline.good_product_bound

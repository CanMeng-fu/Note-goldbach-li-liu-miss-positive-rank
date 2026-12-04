import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

noncomputable section
open Complex Set

namespace LiLiuRemoteSelberg

def bandWeight (w : ℂ) (t : ℝ) : ℂ :=
  (Real.log t : ℂ) * (t:ℂ)^(-1-w)

def bandWeightDeriv (w : ℂ) (t : ℝ) : ℂ :=
  (1-(1+w)*(Real.log t:ℂ)) * (t:ℂ)^(-2-w)

theorem bandWeight_hasDerivAt (w : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bandWeight w) (bandWeightDeriv w t) t := by
  have hlog := (Real.hasDerivAt_log ht.ne').ofReal_comp
  have hpow : HasDerivAt (fun y : ℝ => (y:ℂ)^(-1-w))
      ((-1-w)*(t:ℂ)^(-1-w-1)) t := by
    exact (Complex.deriv_ofReal_cpow_const (-1-w) ht.ne') ▸
      ((differentiableAt_id.ofReal_cpow_const (-1-w) ht.ne').hasDerivAt)
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hi : ((t⁻¹:ℝ):ℂ) * (t:ℂ)^(-1-w) = (t:ℂ)^(-2-w) := by
    rw [Complex.ofReal_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ht']
    congr 1
    ring
  convert hlog.mul hpow using 1
  · rfl
  unfold bandWeightDeriv
  rw [hi, show (-1-w-1 : ℂ) = -2-w by ring]
  ring

theorem bandWeightDeriv_continuousOn (w : ℂ) {A B : ℝ} (hA : 0 < A) :
    ContinuousOn (bandWeightDeriv w) (Icc A B) := by
  intro t ht
  have hn := (hA.trans_le ht.1).ne'
  have hl := (Real.hasDerivAt_log hn).ofReal_comp.continuousAt
  exact ((continuousAt_const.sub (continuousAt_const.mul hl)).mul
    (Complex.continuousAt_ofReal_cpow_const t (-2-w) (Or.inr hn))).continuousWithinAt

private theorem scaled_cpow_le {w : ℂ} (hw : 0 ≤ w.re) {t : ℝ} (ht : 1 ≤ t) (m : ℕ) :
    ‖(t:ℂ)^(-(m:ℂ)-w)‖ * t^m ≤ 1 := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp, ← Real.rpow_natCast, ← Real.rpow_add hp]
  apply Real.rpow_le_one_of_one_le_of_nonpos ht
  simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
  linarith

theorem bandWeight_norm_le {w : ℂ} (hw : 0 ≤ w.re) {t B : ℝ} (ht : 1 ≤ t) (htB : t ≤ B) :
    ‖bandWeight w t‖ * t ≤ Real.log B := by
  have hp : ‖(t:ℂ)^(-1-w)‖ * t ≤ 1 := by simpa using scaled_cpow_le hw ht 1
  rw [bandWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht),
    mul_assoc]
  exact (mul_le_of_le_one_right (Real.log_nonneg ht) hp).trans
    (Real.log_le_log (zero_lt_one.trans_le ht) htB)

theorem bandWeightDeriv_norm_le {w : ℂ} (hw : 0 ≤ w.re) {t B : ℝ} (ht : 1 ≤ t) (htB : t ≤ B) :
    ‖bandWeightDeriv w t‖ * t^2 ≤ 1 + (1+‖w‖)*Real.log B := by
  have hp : ‖(t:ℂ)^(-2-w)‖ * t^2 ≤ 1 := by simpa using scaled_cpow_le hw ht 2
  rw [bandWeightDeriv, norm_mul, mul_assoc]
  apply (mul_le_of_le_one_right (norm_nonneg _) hp).trans
  apply (norm_sub_le _ _).trans
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht)]
  exact add_le_add le_rfl (mul_le_mul (by simpa using norm_add_le (1:ℂ) w)
    (Real.log_le_log (zero_lt_one.trans_le ht) htB) (Real.log_nonneg ht) (by positivity))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.bandWeight_hasDerivAt
#print axioms LiLiuRemoteSelberg.bandWeightDeriv_continuousOn
#print axioms LiLiuRemoteSelberg.bandWeight_norm_le
#print axioms LiLiuRemoteSelberg.bandWeightDeriv_norm_le

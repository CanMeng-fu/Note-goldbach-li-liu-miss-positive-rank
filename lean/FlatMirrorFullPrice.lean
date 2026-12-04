import FlatMirrorCutoff
import FlatMirrorProfile

open MeasureTheory LiLiuPositiveRank LiLiuSelectedMirror

namespace LiLiuFlatMirror

theorem half_rank_le {k : ℕ} (hk : 1000 ≤ k) :
    ((((k+1)/2 : ℕ) : ℝ)) ≤ (501/1000 : ℝ)*k := by
  have h : 2*((k+1)/2) ≤ k+1 := by omega
  have h' : 2*((((k+1)/2 : ℕ) : ℝ)) ≤ (k:ℝ)+1 := by exact_mod_cast h
  have hkR : (1000:ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem full_energy_price {k : ℕ} (hk : 1000 ≤ k) :
    23*energyConstant*(3/4 + 68*((((k+1)/2 : ℕ) : ℝ))^2*(1000/99)) ≤
      (98/100)*budget k := by
  have hC := energyConstant_pos
  have hs : 4096*energyConstant ≤ energySlope := by
    unfold energySlope
    apply (le_div_iff₀ mirror_mass_pos).mpr
    have h := mul_le_mul_of_nonneg_left mirror_profile_energy_lower
      (show (0 : ℝ) ≤ energyConstant*256 by positivity)
    linarith only [h]
  have hr := pow_le_pow_left₀ (Nat.cast_nonneg _) (half_rank_le hk) 2
  have hkR : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hkR 2
  have hb : 23*(3/4 + 68*((((k+1)/2 : ℕ) : ℝ))^2*(1000/99)) ≤
      (98/100)*(1+4096*(k:ℝ)^2) := by
    nlinarith only [hr, hk2]
  rw [frozen_budget_eq]
  have hscale := mul_le_mul_of_nonneg_left hb hC.le
  have hslope := mul_le_mul_of_nonneg_right hs (sq_nonneg (k:ℝ))
  linarith only [hscale, hslope]

/-- The squared mass of the original frozen mirror is at most one thousandth. -/
theorem frozen_mirror_mass_upper : (∫ u : ℝ, mirrorProfile u^2) ≤ 1/1000 := by
  have exp_bound : Real.exp (-8) ≤ 1/1000 := by
    have he : (2.7:ℝ) ≤ Real.exp 1 := le_of_lt ((by norm_num : (2.7:ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
    have he8 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) he 8
    have h8 : 1000 ≤ Real.exp 8 := by
      rw [show (8:ℝ) = (8:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
      linarith only [he8]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h8
  let S := Set.Ioo (0:ℝ) 1
  have hsupport : ∀ u ∉ S, mirrorProfile u^2 = 0 := by
    intro u hu
    simp [mirrorProfile, show ¬(0<u ∧ u<1) from hu]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport (μ := volume)]
  calc
    _ ≤ ∫ _u in S, (1/1000:ℝ) := by
      apply setIntegral_mono_on (mirror_smooth.continuous.pow 2 |>.continuousOn.integrableOn_Icc |>.mono_set
        Set.Ioo_subset_Icc_self) (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo
      intro u hu
      have h : 0<u ∧ u<1 := hu
      have hp := mul_pos h.1 (sub_pos.mpr h.2)
      change (mirrorProfile u)^2 ≤ 1/1000
      rw [mirrorProfile, ite_eq_left h, ← Real.exp_nat_mul]
      apply le_trans (Real.exp_le_exp.mpr ?_) exp_bound
      have ht : -(1:ℝ)/(u*(1-u)) ≤ -4 := (div_le_iff₀ hp).mpr (by nlinarith [sq_nonneg (u-1/2)])
      norm_num
      linarith
    _ = _ := by simp [S,measureReal_def,Real.volume_Ioo]

end LiLiuFlatMirror

#print axioms LiLiuFlatMirror.half_rank_le
#print axioms LiLiuFlatMirror.full_energy_price
#print axioms LiLiuFlatMirror.frozen_mirror_mass_upper

import SelectedMirrorAsymptotics

namespace LiLiuSelectedMirror

open MeasureTheory LiLiuPositiveRank

theorem slope_seventeen_twentieths
    (h : (∫ u : ℝ, deriv mirrorProfile u ^ 2) ≤ (91 / 4) * (∫ u : ℝ, mirrorProfile u ^ 2)) :
    energySlope * (17 / 20)^2 < 60 * Real.sqrt energySlope := by
  have he : Real.exp 1 < 2.719 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : Real.exp 2 < 2.719^2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    exact mul_self_lt_mul_self (Real.exp_pos 1).le he
  have hconst : energyConstant < 59 / 50 := by
    unfold energyConstant
    apply (div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr
    linarith [Real.pi_gt_d2]
  have hs : energySlope ≤ energyConstant * 256 * (91 / 4) := by
    unfold energySlope
    apply (div_le_iff₀ mirror_mass_pos).mpr
    calc
      _ ≤ energyConstant * 256 * ((91 / 4) * (∫ u : ℝ, mirrorProfile u ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity [energyConstant_pos])
      _ = _ := by ring
  have hs83 : Real.sqrt energySlope < 83 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 83)).mpr
    linarith
  have hroot := Real.sqrt_pos.2 energySlope_pos
  calc
    energySlope * (17 / 20)^2 =
        (Real.sqrt energySlope * (17 / 20)^2) * Real.sqrt energySlope := by
      nlinarith only [Real.sq_sqrt energySlope_pos.le]
    _ < 60 * Real.sqrt energySlope :=
      mul_lt_mul_of_pos_right (by linarith) hroot

end LiLiuSelectedMirror

#print axioms LiLiuSelectedMirror.slope_seventeen_twentieths

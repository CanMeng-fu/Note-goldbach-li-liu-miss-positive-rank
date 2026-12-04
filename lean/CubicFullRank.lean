import FrozenFlatFullRank
import MirrorFrozenCubicEnergy

open LiLiuPositiveRank LiLiuSelectedMirror

namespace LiLiuFlatMirror

/-- The cubic lower bound on the frozen profile energy permits the full
multiplicity at thirty times the inverse energy budget. -/
theorem full_rank_thirty : FullRankAtMultiplier 30 := by
  apply full_rank_of_price (by norm_num)
  intro k hk
  have hs : 5440*energyConstant ≤ energySlope := by
    unfold energySlope
    apply (le_div_iff₀ mirror_mass_pos).mpr
    have h := mul_le_mul_of_nonneg_left mirror_profile_cubic_energy_lower
      (mul_nonneg energyConstant_pos.le (by norm_num : (0:ℝ) ≤ 256))
    linarith only [h]
  have hr := pow_le_pow_left₀ (Nat.cast_nonneg _) (half_rank_le hk) 2
  have hkR : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hk2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hkR 2
  have hp : 30*(3/4 + 68*((((k+1)/2 : ℕ):ℝ))^2*(1000/99)) ≤
      (98/100)*(1+5440*(k:ℝ)^2) := by
    nlinarith only [hr,hk2]
  rw [frozen_budget_eq]
  have hscale := mul_le_mul_of_nonneg_left hp energyConstant_pos.le
  have hslope := mul_le_mul_of_nonneg_right hs (sq_nonneg (k:ℝ))
  linarith only [hscale,hslope]

end LiLiuFlatMirror

#print axioms LiLiuFlatMirror.full_rank_thirty

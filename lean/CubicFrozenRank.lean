import FrozenFlatRank
import MirrorFrozenCubicEnergy

noncomputable section
open MeasureTheory Filter LiLiuPositiveRank LiLiuSelectedMirror
namespace LiLiuFlatMirror

private def cubicScale (k : ℕ) := ⌊(313/500:ℝ)*Real.sqrt k⌋₊

private theorem cubicScale_le (k : ℕ) : (cubicScale k:ℝ) ≤ (313/500:ℝ)*Real.sqrt k :=
  Nat.floor_le (by positivity)

private theorem cubic_price {k : ℕ} (hk : 10 ≤ k) :
    energyConstant*(3/4+68*(cubicScale k:ℝ)^2*(1000/99)) ≤
      (999/1000)*(4*Real.sqrt (budget k)) := by
  have hC := energyConstant_pos
  have hs : 5440*energyConstant ≤ energySlope := by
    unfold energySlope
    apply (le_div_iff₀ mirror_mass_pos).mpr
    have h := mul_le_mul_of_nonneg_left mirror_profile_cubic_energy_lower
      (show (0:ℝ) ≤ energyConstant*256 by positivity)
    linarith only [h]
  have hkR : (10:ℝ) ≤ k := by exact_mod_cast hk
  have low : (737/10)*Real.sqrt energyConstant*(k:ℝ) ≤ Real.sqrt (budget k) := by
    apply (Real.le_sqrt (by positivity) (budget_pos _).le).mpr
    rw [frozen_budget_eq,mul_pow,mul_pow,Real.sq_sqrt hC.le]
    have hp := mul_le_mul_of_nonneg_right hs (sq_nonneg (k:ℝ))
    nlinarith only [hp,hC,mul_nonneg hC.le (sq_nonneg (k:ℝ))]
  have hk2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (cubicScale_le k) 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)] at hk2
  let B : ℝ := 3/4+68*(cubicScale k:ℝ)^2*(1000/99)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound : Real.sqrt energyConstant*B ≤ (999/1000)*(4*(737/10))*k := by
    apply (mul_le_mul_of_nonneg_right sqrt_energy_up hB).trans
    dsimp [B]
    linarith only [hk2,hkR]
  calc
    _ = Real.sqrt energyConstant*(Real.sqrt energyConstant*B) := by
      rw [← mul_assoc,← sq,Real.sq_sqrt hC.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
    _ = (999/1000)*(4*((737/10)*Real.sqrt energyConstant*(k:ℝ))) := by ring
    _ ≤ _ := by gcongr

/-- The frozen arithmetic operator at its original strict threshold. -/
theorem frozen_five_fourths_rank :
    LiLiuFrozenReduction.GoalAtRank (fun k => ⌊(5/4:ℝ)*Real.sqrt k⌋₊) := by
  apply frozen_rank_of_flat_scale cubicScale _ _ cubic_price
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hroot.eventually_ge_atTop (1000:ℝ)] with k hk
  change 1000 ≤ Real.sqrt (k:ℝ) at hk
  have h₁ := Nat.lt_floor_add_one ((313/500:ℝ)*Real.sqrt k)
  change _ < (cubicScale k:ℝ)+1 at h₁
  have h₂ := Nat.floor_le (show 0 ≤ (5/4:ℝ)*Real.sqrt k by positivity)
  refine ⟨?_,?_,by linarith only [cubicScale_le k,hk]⟩
  · exact_mod_cast (show (0:ℝ) < cubicScale k by linarith only [h₁,hk])
  · exact_mod_cast (show (⌊(5/4:ℝ)*Real.sqrt k⌋₊:ℝ) ≤ 2*(cubicScale k:ℝ) by linarith only [h₁,h₂,hk])

end LiLiuFlatMirror

#print axioms LiLiuFlatMirror.frozen_five_fourths_rank

import FrozenFlatFullRank
import MirrorFrozenSepticEnergy

noncomputable section
open MeasureTheory Filter LiLiuPositiveRank LiLiuSelectedMirror
namespace LiLiuFlatMirror

private theorem septic_slope : 5760*energyConstant ≤ energySlope := by
  unfold energySlope
  apply (le_div_iff₀ mirror_mass_pos).mpr
  have h := mul_le_mul_of_nonneg_left mirror_profile_septic_energy_lower
    (mul_nonneg energyConstant_pos.le (by norm_num : (0:ℝ) ≤ 256))
  linarith only [h]

private def septicScale (k : ℕ) := ⌊(6381/10000:ℝ)*Real.sqrt k⌋₊

private theorem septicScale_le (k : ℕ) : (septicScale k:ℝ) ≤ (6381/10000:ℝ)*Real.sqrt k :=
  Nat.floor_le (by positivity)

private theorem septic_price {k : ℕ} (hk : 10 ≤ k) :
    energyConstant*(3/4+68*(septicScale k:ℝ)^2*(1000/99)) ≤
      (9999/10000)*(4*Real.sqrt (budget k)) := by
  have hC := energyConstant_pos
  have hs := septic_slope
  have hkR : (10:ℝ) ≤ k := by exact_mod_cast hk
  have low : (7589/100)*Real.sqrt energyConstant*(k:ℝ) ≤ Real.sqrt (budget k) := by
    apply (Real.le_sqrt (by positivity) (budget_pos _).le).mpr
    rw [frozen_budget_eq,mul_pow,mul_pow,Real.sq_sqrt hC.le]
    have hp := mul_le_mul_of_nonneg_right hs (sq_nonneg (k:ℝ))
    nlinarith only [hp,hC,mul_nonneg hC.le (sq_nonneg (k:ℝ))]
  have hk2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (septicScale_le k) 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)] at hk2
  let B : ℝ := 3/4+68*(septicScale k:ℝ)^2*(1000/99)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound : Real.sqrt energyConstant*B ≤ (9999/10000)*(4*(7589/100))*k := by
    apply (mul_le_mul_of_nonneg_right sqrt_energy_refined hB).trans
    dsimp [B]
    linarith only [hk2,hkR]
  calc
    _ = Real.sqrt energyConstant*(Real.sqrt energyConstant*B) := by
      rw [← mul_assoc,← sq,Real.sq_sqrt hC.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
    _ = (9999/10000)*(4*((7589/100)*Real.sqrt energyConstant*(k:ℝ))) := by ring
    _ ≤ _ := by gcongr

/-- The frozen arithmetic operator at its original strict threshold. -/
private theorem septic_rank {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 319/250) :
    LiLiuFrozenReduction.GoalAtRank (fun k => ⌊a*Real.sqrt k⌋₊) := by
  apply frozen_rank_of_height_scale septicScale _ _ septic_price
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hroot.eventually_ge_atTop (12000:ℝ)] with k hk
  change 12000 ≤ Real.sqrt (k:ℝ) at hk
  have h₁ := Nat.lt_floor_add_one ((6381/10000:ℝ)*Real.sqrt k)
  change _ < (septicScale k:ℝ)+1 at h₁
  have h₂ := Nat.floor_le (show 0 ≤ a*Real.sqrt k by positivity)
  refine ⟨?_,?_,by linarith only [septicScale_le k,hk]⟩
  · exact_mod_cast (show (0:ℝ) < septicScale k by linarith only [h₁,hk])
  · exact_mod_cast (show (⌊a*Real.sqrt k⌋₊:ℝ) ≤ 2*(septicScale k:ℝ) by linarith only [h₁,h₂,hk,mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (k:ℝ))])

theorem frozen_319_over_250_rank :
    LiLiuFrozenReduction.GoalAtRank (fun k => ⌊(319/250:ℝ)*Real.sqrt k⌋₊) :=
  septic_rank (by norm_num) (by norm_num)

theorem frozen_51_over_40_rank :
    LiLiuFrozenReduction.GoalAtRank (fun k => ⌊(51/40:ℝ)*Real.sqrt k⌋₊) :=
  septic_rank (by norm_num) (by norm_num)

theorem frozen_127_over_100_rank :
    LiLiuFrozenReduction.GoalAtRank (fun k => ⌊(127/100:ℝ)*Real.sqrt k⌋₊) :=
  septic_rank (by norm_num) (by norm_num)

/-- The half-rank cell loss and the septic energy bound allow a coefficient
up to thirty-three for all k indices. -/
private theorem septic_full_rank {a : ℝ} (ha : 0 < a) (hmax : a ≤ 33) : FullRankAtMultiplier a := by
  apply full_rank_of_half_price ha
  intro k hk
  have hs := septic_slope
  have hr := pow_le_pow_left₀ (Nat.cast_nonneg _) (half_rank_le hk) 2
  have hkR : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hk2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hkR 2
  have hp : 33*(3/4 + 68*((((k+1)/2 : ℕ):ℝ))^2*(1000/99)) ≤
      (99/100)*(1+5760*(k:ℝ)^2) := by
    nlinarith only [hr,hk2]
  rw [frozen_budget_eq]
  have hl := mul_le_mul_of_nonneg_right hmax (by positivity : 0 ≤ (3/4 + 68*((((k+1)/2 : ℕ):ℝ))^2*(1000/99)))
  have hscale := mul_le_mul_of_nonneg_left (hl.trans hp) energyConstant_pos.le
  have hslope := mul_le_mul_of_nonneg_right hs (sq_nonneg (k:ℝ))
  linarith only [hscale,hslope]


theorem full_rank_thirty_three : FullRankAtMultiplier 33 := septic_full_rank (by norm_num) (by norm_num)
theorem full_rank_thirty_two : FullRankAtMultiplier 32 := septic_full_rank (by norm_num) (by norm_num)

end LiLiuFlatMirror

#print axioms LiLiuFlatMirror.frozen_319_over_250_rank
#print axioms LiLiuFlatMirror.frozen_51_over_40_rank
#print axioms LiLiuFlatMirror.full_rank_thirty_three
#print axioms LiLiuFlatMirror.frozen_127_over_100_rank
#print axioms LiLiuFlatMirror.full_rank_thirty_two

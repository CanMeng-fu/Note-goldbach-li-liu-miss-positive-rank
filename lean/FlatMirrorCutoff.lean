import MirrorFrozenEnergyLower
import SelectedMirrorAsymptotics

noncomputable section
open MeasureTheory Filter LiLiuSelectedMirror LiLiuPositiveRank
namespace LiLiuFlatMirror

def flatScale (k : ℕ) := ⌊(73/125:ℝ)*Real.sqrt k⌋₊

theorem flatScale_le (k : ℕ) : (flatScale k:ℝ) ≤ (73/125:ℝ)*Real.sqrt k :=
  Nat.floor_le (by positivity)

theorem flatScale_enough {k : ℕ} (hk : 3000 ≤ Real.sqrt k) :
    ⌊(7/6:ℝ)*Real.sqrt k⌋₊ ≤ 2*flatScale k ∧ 0 < flatScale k := by
  have h₁ := Nat.lt_floor_add_one ((73/125:ℝ)*Real.sqrt k)
  change _ < (flatScale k:ℝ)+1 at h₁
  have h₂ := Nat.floor_le (show 0 ≤ (7/6:ℝ)*Real.sqrt k by positivity)
  constructor
  · exact_mod_cast (show (⌊(7/6:ℝ)*Real.sqrt k⌋₊:ℝ) ≤ 2*(flatScale k:ℝ) by linarith)
  · exact_mod_cast (show (0:ℝ) < flatScale k by linarith)

theorem sqrt_energy_refined : Real.sqrt energyConstant ≤ 217/200 := by
  have he : Real.exp 1 < 2.719 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : Real.exp 2 < 2.719^2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add,sq]
    exact mul_self_lt_mul_self (Real.exp_pos 1).le he
  have hu : energyConstant < (217/200:ℝ)^2 := by
    unfold energyConstant
    apply (div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr
    linarith [Real.pi_gt_d2]
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)

theorem sqrt_energy_up : Real.sqrt energyConstant ≤ 109/100 :=
  sqrt_energy_refined.trans (by norm_num)

theorem energy_price_at_flatScale {k : ℕ} (hk : 10 ≤ k) :
    energyConstant*(3/4+68*(flatScale k:ℝ)^2*(1000/99)) ≤
      (999/1000)*(4*Real.sqrt (budget k)) := by
  have hA := mirror_mass_pos
  have hC := energyConstant_pos
  have hs : 4096*energyConstant ≤ energySlope := by
    unfold energySlope
    apply (le_div_iff₀ hA).mpr
    have hp := mul_le_mul_of_nonneg_left mirror_profile_energy_lower
      (show (0:ℝ) ≤ energyConstant*256 by positivity)
    linarith only [hp]
  have hkR : (10:ℝ) ≤ k := by exact_mod_cast hk
  have low : (64*Real.sqrt energyConstant*(k:ℝ)) ≤ Real.sqrt (budget k) := by
    apply (Real.le_sqrt (by positivity) (budget_pos _).le).mpr
    rw [frozen_budget_eq]
    have hp := mul_le_mul_of_nonneg_right hs (sq_nonneg (k:ℝ))
    rw [mul_pow,mul_pow,Real.sq_sqrt hC.le]
    linarith only [hp,hC]
  have hk2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (flatScale_le k) 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)] at hk2
  let B : ℝ := 3/4+68*(flatScale k:ℝ)^2*(1000/99)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound : Real.sqrt energyConstant*B ≤ (999/1000)*256*k := by
    apply (mul_le_mul_of_nonneg_right sqrt_energy_up hB).trans
    dsimp [B]
    linarith only [hk2,hkR]
  calc
    _ = Real.sqrt energyConstant*(Real.sqrt energyConstant*B) := by
      rw [← mul_assoc,← sq,Real.sq_sqrt hC.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
    _ = (999/1000)*(4*(64*Real.sqrt energyConstant*(k:ℝ))) := by ring
    _ ≤ _ := by gcongr

end LiLiuFlatMirror
#print axioms LiLiuFlatMirror.energy_price_at_flatScale

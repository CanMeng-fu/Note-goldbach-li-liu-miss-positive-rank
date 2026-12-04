import SelectedMirrorAsymptotics
import MirrorEnergyUpper

namespace LiLiuSelectedMirror

open MeasureTheory LiLiuPositiveRank

/-- For every fixed C < 256/17 the kth genuine positive eigenvalue exceeds
C times the singular series divided by the frozen budget. -/
theorem actual_selected_full_rank {C : ℝ} (hc : 0 < C) (hC : C < 256/17) :
    FullRankAtMultiplier C := by
  let ε := (256/17-C)/(2*C)
  have ep : 0 < ε := div_pos (sub_pos.mpr hC) (by positivity)
  let E := energyConstant*((1+ε⁻¹)/4)
  let L := (1+ε)*(17/64)*energySlope
  have ap := energyConstant_pos
  have bp := energySlope_pos
  have Epos : 0 < E := by dsimp [E]; positivity
  have Lpos : 0 < L := by dsimp [L]; positivity
  have eq : ε*(2*C) = 256/17-C := div_mul_cancel₀ _ (by positivity)
  have gap : C*L < 4*energySlope := by
    change C*((1+ε)*(17/64)*energySlope) < 4*energySlope
    rw [← mul_assoc]
    apply mul_lt_mul_of_pos_right _ bp
    nlinarith only [eq,hC]
  apply full_rank_of_energy_bound hc Epos Lpos gap
  intro N r hn hr x hx
  apply (mirrorTest_physicalEnergy_young hn hr x hx ep).trans_eq
  dsimp [E,L,energyConstant,energySlope]
  ring

end LiLiuSelectedMirror

#print axioms LiLiuSelectedMirror.actual_selected_full_rank

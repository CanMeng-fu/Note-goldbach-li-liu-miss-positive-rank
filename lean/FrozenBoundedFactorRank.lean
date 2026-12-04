import FrozenRoughFactorRank
import RemoteBoundedFactorForm

noncomputable section
open Filter MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

/-- An original-height lower bound on the two-long-prime block plus the
signed Type II factor sum suffices for all the original spectral indices. -/
theorem bounded_factor_floor_suffices {δ ρ D K η : ℝ} (hη : 0<η) (hδ : 0<δ)
    (hhalf : (1:ℝ)/2≤ρ) (hρ' : ρ<3/2) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          TransferredFloor (fun t z => boundedFactorForm N D δ ρ h c η t z) c K N k) → Goal) := by
  apply transferred_floor_suffices hδ hhalf hρ' hD hK (fun N h c {_r} t z => boundedFactorForm N D δ ρ h c η t z)
  intro H h c a hH hh hc ha
  have hρ : 0<ρ := (by norm_num : (0:ℝ)<1/2).trans_le hhalf
  exact eventually_bounded_factor_transfer (show 1≤D by linarith) hH hδ hρ hh hc hη ha

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.bounded_factor_floor_suffices

import FrozenShortIncidentRank
import RemotePresetGram
import RemotePresetDiagonalLoss

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology

namespace LiLiuRemoteSelberg

/-- The two prime endpoints may be capped at prescribed exponents a>1 and
D>4, respectively. No cutoff is chosen in response to the modulus or the gain. -/
theorem preset_short_incident_suffices {a D K : ℝ} (ha : 1<a) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
          ShortIncidentFloor a c K D h N k) → Goal) := by
  let θ : ℝ := 1/16
  have hθ : 0<θ := by norm_num [θ]
  have hD1 : 1≤D := by linarith
  have hq : 0<(1:ℝ)/24 := by norm_num
  filter_upwards [eventually_preset_gram hD (show 0<θ/3 by positivity) hq,
    eventually_preset_diagonal_loss hD (show 0<θ/3 by positivity) hq,
    eventually_short_incident_implies_interior ha] with c hgram hdiag hshort
  obtain ⟨hc,hshort⟩ := hshort
  have hg := modelGain_pos (zero_lt_one.trans hc)
  let B := 4*Real.pi*c+K
  have hB : 0≤B := by dsimp [B]; positivity
  have hscale : (1/24:ℝ)*modelGain c = modelGain c/8/3 := by ring
  have hgr := hgram B hB
  rw [hscale] at hgr hdiag
  let J (n : ℕ) := lowPowerMax n 1
  have hcmp := offDiagonal_comparison_of_parts J (lowPowerMax_controlled zero_lt_one
    (by norm_num : (1:ℝ)<2)) hD1 hθ (show 0 < modelGain c/8 by positivity) hgr hdiag
  have hp := bounded_prime_pair_floor_suffices_given zero_lt_one (by norm_num : (1:ℝ)<2)
    hc hK D hD1 (offDiagonal_surplus_of_comparison J hcmp)
  have hl := bounded_large_prime_floor_suffices_given hc hK D hD1 hp
  obtain ⟨h,hh,hcrit⟩ := pruned_prime_floor_suffices_given hc hK D hD1 hl
  refine ⟨hc,h,hh,?_⟩
  intro hlow
  apply hcrit
  filter_upwards [hlow,hshort D (by linarith)] with N hsmall hstep
  intro inst he hN hgrh k hm
  let L := Real.log N
  obtain ⟨v,hv,V,hd,hV⟩ := hstep inst he K h (hsmall inst he hN hgrh hm)
  exact ⟨0,L,D*L,v,hv,V,hd,hV⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.preset_short_incident_suffices
#print axioms LiLiuRemoteSelberg.offDiagonal_comparison_of_parts
#print axioms LiLiuRemoteSelberg.offDiagonal_surplus_of_comparison
#print axioms LiLiuRemoteSelberg.eventually_short_incident_implies_interior

import RemotePrimePairTransfer
import FrozenSiftedArithmeticRank

noncomputable section
open Filter MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Both coordinates of each remaining off-diagonal term are ordinary primes.
The dimension margin d is fixed before the truncation exponent and conductor. -/
def PrimePairFloor (d a c D : ℝ) (N k : ℕ) : Prop :=
  let r := 2*k
  let L := Real.log N
  let s := fun j : Fin r => gridPoint c L j
  ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    k+⌊(r:ℝ)*d⌋₊ ≤ Module.finrank ℂ U ∧ ∀ z ∈ U,
      -(modelGain c/8)*L^2*‖z‖^2 ≤ primeFarOffDiagonal N (lowPowerMax N a) D s z

theorem prime_pair_floor_suffices {a c d : ℝ} (ha : 0<a) (ha2 : a<2) (hc : 1<c) (hd : 0<d) :
    ∃ D : ℝ, 1≤D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        PrimePairFloor d a c D N k) → Goal) := by
  have hc0 := zero_lt_one.trans hc
  have hd' : 0<d/2 := by positivity
  obtain ⟨D,hD,hcrit⟩ := far_arithmetic_floor_suffices_with hd' _ (lowPowerMax_controlled ha ha2) hc
  refine ⟨D,hD,?_⟩
  intro hprime
  apply hcrit
  let g := modelGain c
  have hg : 0<g := modelGain_pos hc0
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hprime,eventually_twice_frozen_rank_le,htend.eventually_ge_atTop (1:ℝ),
    eventually_prime_far_transfer hD ha ha2 hc0 (K:=4*Real.pi*c) (by positivity) hd' (show 0<g/8 by positivity)]
    with N hp hrange hlog hcomp
  intro inst he hlarge hgrh
  dsimp only
  intro hm
  let L := Real.log N
  let k := max 1 ⌊L^2⌋₊
  let r := 2*k
  let H := lowPowerMax N a
  let s := fun j : Fin r => gridPoint c L j
  change (1:ℝ)≤L at hlog
  have hL : 0<L := zero_lt_one.trans_le hlog
  have hr : (r:ℝ)≤2*L^2 := hrange
  have hH : 1≤H := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hlog ha.le)
  obtain ⟨U,hU,eU⟩ := hp inst he hlarge hgrh hm
  obtain ⟨W,hW,eW⟩ := hcomp inst he hgrh H hH le_rfl r (fun j => gridHeight c L j) (gridHeight_le hc0 hL hr)
  refine ⟨U ⊓ W,?_,?_⟩
  · have hbudget : ⌊(r:ℝ)*(d/2)⌋₊ + Module.finrank ℂ (_ ⧸ W) ≤ ⌊(r:ℝ)*d⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith only [Nat.floor_le (show 0≤(r:ℝ)*(d/2) by positivity),hW]
    have hdim := finrank_intersect_loss U W
    change k+⌊(r:ℝ)*d⌋₊ ≤ Module.finrank ℂ U at hU
    change k+⌊(r:ℝ)*(d/2)⌋₊ ≤ Module.finrank ℂ (U ⊓ W : Submodule ℂ _)
    dsimp only [k,r,L] at *
    omega
  · intro z hz
    have h1 := (abs_le.mp (eW z hz.2)).1
    have h2 := eU z hz.1
    change -(g/8*L^2*‖z‖^2) ≤ farOffDiagonal N H D s z-primeFarOffDiagonal N H D s z at h1
    change -(g/8)*L^2*‖z‖^2 ≤ primeFarOffDiagonal N H D s z at h2
    change -(g/4)*L^2*‖z‖^2 ≤ farOffDiagonal N H D s z
    linarith only [h1,h2]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prime_pair_floor_suffices


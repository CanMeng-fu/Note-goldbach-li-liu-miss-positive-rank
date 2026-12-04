import FrozenInteriorPrimeRank
import RemoteLongPrimeFloor
import RemotePrunedMixedEdges

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Only edges with a prime at most N^a are used in this signed inequality. -/
def ShortIncidentFloor (a c K D h : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/16 ∧ ∀ z ∈ V,
      -(modelGain c/128)*L^2*‖z‖^2 ≤ prunedShortIncident N D
        (fun j : Fin r => shiftPoint c L v j) z (excludedPrimeBands c L D h) (Real.exp (a*L))

theorem eventually_short_incident_implies_interior {a : ℝ} (ha : 1<a) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∀ D : ℝ, 0<D → ∀ᶠ N : ℕ in atTop,
      ∀ (_ : NeZero N), Even N → let k := max 1 ⌊(Real.log N)^2⌋₊
      ∀ K h : ℝ, ShortIncidentFloor a c K D h N k → InteriorPrimeFloor c K D h N k := by
  filter_upwards [eventually_long_prime_floor ha (by norm_num : (0:ℝ)<1/128)] with c h
  refine ⟨h.1,?_⟩
  intro D hD
  filter_upwards [h.2 D hD,eventually_twice_frozen_rank_le] with N hf hsize
  intro inst he k K h hs
  let L := Real.log N
  let r := 2*k
  let P := excludedPrimeBands c L D h
  obtain ⟨v,hv,V,hd,hq⟩ := hs
  refine ⟨v,hv,V,hd,?_⟩
  intro z hz
  let s (j : Fin r) := shiftPoint c L v j
  have hr : (r:ℝ)≤2*L^2 := hsize
  have h1 := hq z hz
  have h2 := hf inst he r hr v P z
  change -(modelGain c/128)*L^2*‖z‖^2 ≤ prunedShortIncident N D s z P (Real.exp (a*L)) at h1
  change -((1/128)*modelGain c)*L^2*‖z‖^2 ≤
    prunedPrimeForm N D s z (fun n => P n ∨ (n:ℝ)≤Real.exp (a*L)) at h2
  change -(modelGain c/64)*L^2*‖z‖^2 ≤ prunedPrimeForm N D s z P
  rw [prunedPrimeForm_split_short N D s z P (Real.exp (a*L))]
  linarith only [h1,h2]

/-- For any fixed exponent above one the whole block with both primes
larger than that power can be omitted in the original positive-rank problem. -/
theorem short_incident_floor_suffices {a K : ℝ} (ha : 1<a) (hK : 0≤K) :
    ∃ c D h : ℝ, 1<c ∧ 1≤D ∧ 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
          ShortIncidentFloor a c K D h N k) → Goal) := by
  obtain ⟨c,hc,hstep⟩ := (eventually_short_incident_implies_interior ha).exists
  obtain ⟨D,h,hD,hh,hcrit⟩ := interior_prime_floor_suffices hc hK
  refine ⟨c,D,h,hc,hD,hh,?_⟩
  intro hshort
  apply hcrit
  filter_upwards [hshort,hstep D (zero_lt_one.trans_le hD)] with N hs ht
  intro inst he hN hgrh k hm
  exact ht inst he K h (hs inst he hN hgrh hm)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_incident_floor_suffices

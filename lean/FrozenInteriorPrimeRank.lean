import FrozenPeriodicPrimeRank
import RemotePrunedPairGeometry

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

def excludedPrimeBands (c L D h : ℝ) (n : ℕ) : Prop :=
  periodicLogBand c L 0 h n ∨ endpointBands c L D h n

noncomputable instance (c L D h : ℝ) : DecidablePred (excludedPrimeBands c L D h) :=
  fun n => inferInstanceAs (Decidable (periodicLogBand c L 0 h n ∨
    periodicLogBand c L L h n ∨ periodicLogBand c L (D*L) h n))

/-- Both coordinates of every surviving pair have polynomial size, and the
larger coordinate lies strictly between the two shortened cutoffs. -/
theorem eventually_interior_pair {h : ℝ} (hh : 0<h) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ (c D : ℝ) (p q : ℕ), 0<p → 0<q → p≠q →
        Real.log p≤D*L → Real.log q≤D*L → residueSign N p q≠0 →
        ¬excludedPrimeBands c L D h p → ¬excludedPrimeBands c L D h q →
        h*L < min (Real.log p) (Real.log q) ∧
          (1+h)*L < max (Real.log p) (Real.log q) ∧
          max (Real.log p) (Real.log q) < (D-h)*L := by
  filter_upwards [eventually_pruned_pair_geometry hh] with N hg
  intro L c D p q hp hq hne hpx hqx hsign hpb hqb
  have small (n : ℕ) (hn : ¬excludedPrimeBands c L D h n) : h*L<Real.log n := by
    by_contra! hc
    apply hn
    refine Or.inl ⟨0,?_⟩
    simpa only [Int.cast_zero,zero_mul,sub_zero,abs_of_nonneg (Real.log_natCast_nonneg n)] using hc
  exact ⟨lt_min (small p hpb) (small q hqb),hg c D p q hp hq hne hpx hqx hsign
    (fun hb => hpb (Or.inr hb)) (fun hb => hqb (Or.inr hb))⟩

/-- The remaining lower bound refers only to the interior prime pairs, with
the same Selberg weights as in the original finite truncation. -/
def InteriorPrimeFloor (c K D h : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/16 ∧ ∀ z ∈ V,
      -(modelGain c/64)*L^2*‖z‖^2 ≤ prunedPrimeForm N D (fun j : Fin r => shiftPoint c L v j) z
        (excludedPrimeBands c L D h)

theorem interior_prime_floor_suffices {c K : ℝ} (hc : 1<c) (hK : 0≤K) :
    ∃ D h : ℝ, 1≤D ∧ 0<h ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        InteriorPrimeFloor c K D h N k) → Goal) := by
  obtain ⟨D,h,hD,hh,hcrit⟩ := pruned_prime_floor_suffices hc hK
  refine ⟨D,h,hD,hh,?_⟩
  intro hfloor
  apply hcrit
  filter_upwards [hfloor] with N hf
  intro inst he hex hgrh k hm
  let L := Real.log N
  obtain ⟨v,hv,V,hd,hq⟩ := hf inst he hex hgrh hm
  exact ⟨0,L,D*L,v,hv,V,hd,hq⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_interior_pair
#print axioms LiLiuRemoteSelberg.interior_prime_floor_suffices

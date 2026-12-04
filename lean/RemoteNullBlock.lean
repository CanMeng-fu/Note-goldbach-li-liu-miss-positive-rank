import RemoteDetection
import RemoteIndependentSamples
import RemoteNullGeometry

namespace LiLiuRemoteNull

open Filter Set MeasureTheory ConditionalGoldbach GoldbachSpectral435
open GoldbachSpectral435.PhysicalTests GoldbachSpectral435.FiniteDiscrepancy
open LiLiuPositiveRank LiLiuRemoteDetection LiLiuCentralOddSamples LiLiuCommonPhysicalFamily

/-- All finite test weights carried by one open set. -/
def supportedWeights (U : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | f ∈ weights ∧ tsupport f ⊆ U}
  zero_mem' := ⟨weights.zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨wf,sf⟩ ⟨wg,sg⟩
    exact ⟨weights.add_mem wf wg, (tsupport_add f g).trans (union_subset sf sg)⟩
  smul_mem' := by
    rintro c f ⟨wf,sf⟩
    exact ⟨weights.smul_mem c wf,(tsupport_smul_subset_right (fun _ : ℝ => c) f).trans sf⟩

/-- Beyond every cutoff there is a common real space of smooth weights. The
actual residual quadratic form vanishes identically on it, and it separates
all central mirror directions through the mixed residual pairing. -/
theorem eventually_separating_null_block :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      Even N → Real.exp 10 < (N:ℝ) → frozenLocalGRH N →
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2) * LiLiuPositiveRank.singularSeries N / (32*k) →
      ∀ (ha : alpha N < beta) (r : ℕ) (hr : 0 < r), r ≤ k →
      ∀ R : ℕ, ∃ (d : ℕ) (hd : 0 < d) (U : Set ℝ)
        (wf : ∀ g : supportedWeights U, FiniteModelWeight (g : ℝ → ℝ)),
        let W := supportedWeights U
        IsOpen U ∧ AvoidsShifts U d ∧ U ⊆ Ioi ((R:ℝ)/(d*N:ℕ)) ∧
        (∀ g : W, let v := testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g (wf g)
          inner ℂ v (residualOperator ha N v) = 0) ∧
        ∀ x : Fin (2*r) → ℝ, x ≠ 0 → ∃ g : W,
          (inner ℂ (testVector N N (NeZero.pos N) (mirrorTest r x) (mirrorWeight hr x))
            (residualOperator ha N (testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g (wf g)))).re ≠ 0 := by
  classical
  filter_upwards [eventually_injective_remote_samples] with N sampling
  intro instN k he hl hg hm ha r hr hk R
  obtain ⟨p, hp⟩ := exists_independent_remote_samples (sampling hm r hr hk).1 (max R N)
  let d := Finset.univ.sup p + 1
  have hd : 0 < d := Nat.zero_lt_succ _
  have hn := NeZero.pos N
  have hM : 0 < (d*N:ℕ) := Nat.mul_pos hd hn
  obtain ⟨U,ou,cu,hu⟩ := open_of_avoids (Set.finite_range _).isCompact
    (grid_avoids hd hn p hp.injective_residue hp.ne_neg)
  let V := U ∩ Ioi ((R:ℝ)/(d*N:ℕ))
  let W := supportedWeights V
  let wf (g : W) : FiniteModelWeight (g : ℝ → ℝ) := Classical.choice g.property.1
  have avoid : AvoidsShifts V d := fun x hx y hy => hu x hx.1 y hy.1
  refine ⟨d,hd,V,wf,ou.inter isOpen_Ioi,avoid,inter_subset_right,?_,?_⟩
  · intro g
    have supp := (subset_tsupport (g : ℝ → ℝ)).trans g.property.2
    have ar := arithmetic_zero_of_avoids (N := N) hd avoid g (wf g) supp
    have mo := continuousModel_zero_of_avoids avoid N g supp
    exact ((exact_form N d hd he hl hg ha g (wf g)).2).trans (by rw [ar,mo,sub_zero])
  · intro x hx
    obtain ⟨i,hi⟩ : ∃ i, oddSampleMap N r x (p i : ZMod N) ≠ 0 := by
      by_contra! all
      apply hx
      apply hp.bijective.1
      funext i
      simpa using all i
    have piM : p i < d*N := (Nat.lt_succ_of_le (Finset.le_sup (f := p) (Finset.mem_univ i))).trans_le
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hn)
    have mem : (p i:ℝ)/(d*N:ℕ) ∈ V := by
      refine ⟨cu ⟨i,rfl⟩,?_⟩
      change (R:ℝ)/(d*N:ℕ) < (p i:ℝ)/(d*N:ℕ)
      exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hM : 0 < ((d*N:ℕ):ℝ))).mpr
        (by exact_mod_cast (le_max_left R N).trans_lt (hp.prime_facts i).1)
    obtain ⟨g,w,sg,_,v⟩ := detect_at_prime_in hd he hl hg ha (mirrorTest r x) (mirrorWeight hr x)
      (hp.prime_facts i).2.1 (hp.prime_facts i).2.2 (le_max_right R N)
      (hp.prime_facts i).1 piM hi (ou.inter isOpen_Ioi) mem
    have inside : g ∈ W := ⟨⟨w⟩,sg⟩
    refine ⟨⟨g,inside⟩,?_⟩
    exact v

end LiLiuRemoteNull

#print axioms LiLiuRemoteNull.eventually_separating_null_block

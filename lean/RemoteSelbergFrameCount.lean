import RemoteSingularCount

noncomputable section
open Matrix Filter Set LiLiuRemoteSingular
open scoped Topology

namespace LiLiuRemoteSelberg

/-- A lower synthesis bound on an m-dimensional subspace gives at least m
Gram eigenvalues at or above the squared bound, with multiplicity. -/
theorem frame_gram_count_ge {ι : Type*} [Fintype ι] {r m : ℕ} {p : ℝ}
    (A : Matrix ι (Fin r) ℂ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin r)))
    (hp : 0 < p) (hm : m ≤ Module.finrank ℂ W)
    (hW : ∀ z ∈ W, p*‖z‖ ≤ ‖A.toEuclideanLin z‖) :
    m ≤ (largeDirections A p).card := by
  classical
  let eig := (isHermitian_conjTranspose_mul_self A).eigenvalues
  -- A slightly lower threshold can be chosen without admitting another eigenvalue.
  have hsep : ∀ᶠ t : ℝ in 𝓝 p, ∀ i, eig i < p^2 → eig i < t^2 := by
    rw [eventually_all]
    intro i
    by_cases hi : eig i < p^2
    · have he : ∀ᶠ t : ℝ in 𝓝 p, eig i < t^2 :=
        (isOpen_lt continuous_const (continuous_id.pow 2)).eventually_mem hi
      exact he.mono fun _ ht _ => ht
    · exact .of_forall fun _ h => False.elim (hi h)
  have hpos : ∀ᶠ t : ℝ in 𝓝 p, 0 < t := eventually_gt_nhds hp
  have hleft : ∀ᶠ t : ℝ in 𝓝[<] p, t < p := self_mem_nhdsWithin
  obtain ⟨t, ⟨ht, ht0⟩, htp⟩ := (((hsep.and hpos).filter_mono nhdsWithin_le_nhds).and hleft).exists
  have hsub : largeDirections A t ⊆ largeDirections A p := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact le_of_not_gt fun h => (ht i h).not_ge (Finset.mem_filter.mp hi).2
  have hdis : Disjoint W (smallSubspace A t) := by
    apply Submodule.disjoint_def.mpr
    intro z hz hsmall
    by_contra hne
    have hlt := mul_lt_mul_of_pos_right htp (norm_pos_iff.mpr hne)
    exact hlt.not_ge ((hW z hz).trans (smallSubspace_norm_le A ht0.le hsmall))
  have hd := Submodule.finrank_add_finrank_le_of_disjoint hdis
  have hq := (smallSubspace A t).finrank_quotient_add_finrank
  rw [smallSubspace_codim] at hq
  exact (show m ≤ (largeDirections A t).card by omega).trans (Finset.card_le_card hsub)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.frame_gram_count_ge

import RemoteSingularCount

noncomputable section
open Finset LiLiuRemoteSingular

namespace LiLiuRemoteSelberg

/-- A finite family in a complex inner product space has the same synthesis
estimate as its coordinates in an orthonormal basis of its span. -/
theorem hilbert_column_norm_subspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {r : ℕ} (G : Fin r → H) {B M : ℝ}
    (hM : 0 < M) (hG : ∀ j, ‖G j‖ ≤ B) :
    ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V) : ℝ) ≤ (r : ℝ) * (B/M)^2 ∧
      ∀ z ∈ V, ‖∑ j, z j • G j‖ ≤ M * ‖z‖ := by
  classical
  let S := Submodule.span ℂ (Set.range G)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range G)
  let g (j : Fin r) : S := ⟨G j, Submodule.subset_span ⟨j,rfl⟩⟩
  let b := stdOrthonormalBasis ℂ S
  let A : Matrix (Fin (Module.finrank ℂ S)) (Fin r) ℂ := fun i j => b.repr (g j) i
  refine ⟨smallSubspace A M, ?_, ?_⟩
  · rw [smallSubspace_codim]
    have hmass : ((largeDirections A M).card : ℝ) * M^2 ≤ (r : ℝ) * B^2 := by
      apply (largeDirections_mass_le A M).trans
      calc
        _ = ∑ j, ‖G j‖^2 := by
          apply sum_congr rfl fun j _ => ?_
          change (∑ i, ‖b.repr (g j) i‖^2) = _
          rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
          rfl
        _ ≤ ∑ _j : Fin r, B^2 :=
          sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hG j) 2
        _ = _ := by simp
    calc
      _ ≤ (r : ℝ) * B^2 / M^2 := (le_div_iff₀ (sq_pos_of_pos hM)).mpr hmass
      _ = _ := by rw [div_pow]; ring
  · intro z hz
    have hmap : A.toEuclideanLin z = b.repr (∑ j, z j • g j) := by
      rw [map_sum]
      simp only [map_smul]
      apply PiLp.ext
      intro i
      change (∑ j, b.repr (g j) i * z j) = (∑ j, z j • b.repr (g j)).ofLp i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have hnorm : ‖A.toEuclideanLin z‖ = ‖∑ j, z j • G j‖ := by
      rw [hmap, b.repr.norm_map]
      change ‖S.subtype (∑ j, z j • g j)‖ = _
      simp only [map_sum, map_smul]
      rfl
    exact hnorm ▸ smallSubspace_norm_le A hM.le hz

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.hilbert_column_norm_subspace

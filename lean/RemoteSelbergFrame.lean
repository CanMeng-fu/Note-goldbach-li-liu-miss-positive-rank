import RemoteSingularCount

noncomputable section
open Finset LiLiuRemoteSingular

namespace LiLiuRemoteSelberg

/-- Discarding the large singular directions of the column errors preserves a
lower frame bound on the remaining coefficient subspace. -/
theorem frame_lower_on_subspace {ι : Type*} [Fintype ι] {r : ℕ}
    (G P : Fin r → EuclideanSpace ℂ ι) {p e η : ℝ} (hη : 0 < η)
    (hP : ∀ z : EuclideanSpace ℂ (Fin r), p * ‖z‖ ≤ ‖∑ j, z j • P j‖)
    (herr : ∀ j, ‖G j - P j‖ ≤ e) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W) : ℝ) * η^2 ≤ (r : ℝ)*e^2 ∧
      ∀ z ∈ W, (p-η)*‖z‖ ≤ ‖∑ j, z j • G j‖ := by
  classical
  let E : Matrix ι (Fin r) ℂ := fun l j => (G j-P j) l
  refine ⟨smallSubspace E η, ?_, ?_⟩
  · rw [smallSubspace_codim]
    refine (largeDirections_mass_le E η).trans ?_
    calc
      _ = ∑ j, ‖G j-P j‖^2 := by
        apply sum_congr rfl
        intro j _
        exact (EuclideanSpace.norm_sq_eq (G j-P j)).symm
      _ ≤ ∑ _j : Fin r, e^2 := sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (herr j) 2
      _ = _ := by simp
  · intro z hz
    have hEz : E.toEuclideanLin z = ∑ j, z j • (G j-P j) := by
      apply PiLp.ext
      intro l
      change (∑ j, E l j * z j) = (∑ j, z j • (G j-P j)).ofLp l
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have hs := smallSubspace_norm_le E hη.le hz
    simp only [hEz, smul_sub, sum_sub_distrib] at hs
    have ht := (abs_le.mp (abs_norm_sub_norm_le (∑ j, z j • G j) (∑ j, z j • P j))).1
    linarith only [hs,ht,hP z]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.frame_lower_on_subspace

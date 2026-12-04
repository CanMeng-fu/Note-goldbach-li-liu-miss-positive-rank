import RemoteSingularCount

noncomputable section
open Complex Finset Matrix LiLiuRemoteSingular
open scoped InnerProductSpace ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Outside at most the squared Frobenius norm divided by the squared
threshold many dimensions, the real quadratic form is uniformly small. -/
theorem frobenius_subspace {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)*τ^2 ≤ ∑ i,∑ j,‖A i j‖^2 ∧
      ∀ z ∈ W, |(∑ i,∑ j,z i*conj (z j)*A i j).re| ≤ τ*‖z‖^2 := by
  refine ⟨smallSubspace Aᵀ τ,?_,?_⟩
  · rw [smallSubspace_codim]
    exact largeDirections_mass_le Aᵀ τ
  · intro z hz
    have he : (∑ i,∑ j,z i*conj (z j)*A i j) = inner ℂ z (Aᵀ.toEuclideanLin z) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
      change _ = dotProduct (star z.ofLp) (Aᵀ *ᵥ z.ofLp)
      rw [dot_mulVec_eq_sum_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [Pi.star_apply,Complex.star_def,transpose_apply]
      ring
    rw [he]
    calc
      _ ≤ ‖inner ℂ z (Aᵀ.toEuclideanLin z)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖z‖*‖Aᵀ.toEuclideanLin z‖ := norm_inner_le_norm _ _
      _ ≤ ‖z‖*(τ*‖z‖) := mul_le_mul_of_nonneg_left (smallSubspace_norm_le Aᵀ hτ.le hz) (norm_nonneg _)
      _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.frobenius_subspace

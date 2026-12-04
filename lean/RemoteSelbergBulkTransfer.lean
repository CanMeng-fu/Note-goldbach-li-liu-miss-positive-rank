import RemoteSingularCount

noncomputable section
open Finset LiLiuRemoteSingular

namespace LiLiuRemoteSelberg

private theorem column_norm_subspace {ι : Type*} [Fintype ι] {r : ℕ}
    (G : Fin r → EuclideanSpace ℂ ι) {B M : ℝ} (hM : 0 < M) (hG : ∀ j, ‖G j‖ ≤ B) :
    ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)*(B/M)^2 ∧
      ∀ z ∈ V, ‖∑ j, z j • G j‖ ≤ M*‖z‖ := by
  classical
  let A : Matrix ι (Fin r) ℂ := fun l j => G j l
  refine ⟨smallSubspace A M, ?_, ?_⟩
  · rw [smallSubspace_codim]
    have h : ((largeDirections A M).card:ℝ)*M^2 ≤ (r:ℝ)*B^2 := by
      apply (largeDirections_mass_le A M).trans
      calc
        _ = ∑ j, ‖G j‖^2 := sum_congr rfl fun j _ => (EuclideanSpace.norm_sq_eq (G j)).symm
        _ ≤ ∑ _j : Fin r, B^2 := sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hG j) 2
        _ = _ := by simp
    calc
      _ ≤ (r:ℝ)*B^2/M^2 := (le_div_iff₀ (sq_pos_of_pos hM)).mpr h
      _ = _ := by rw [div_pow]; ring
  · intro z hz
    have hA : A.toEuclideanLin z = ∑ j, z j • G j := by
      apply PiLp.ext
      intro l
      change (∑ j, G j l * z j) = (∑ j, z j • G j).ofLp l
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact sum_congr rfl fun j _ => mul_comm _ _
    exact hA ▸ smallSubspace_norm_le A hM.le hz

/-- Simultaneous bounds for the original synthesis operator and its error give
a Gram comparison on the intersection of the two retained subspaces. -/
theorem bulk_gram_transfer {ι : Type*} [Fintype ι] {r : ℕ}
    (G P : Fin r → EuclideanSpace ℂ ι) {B e M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hG : ∀ j, ‖G j‖ ≤ B) (he : ∀ j, ‖G j-P j‖ ≤ e) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤
        (r:ℝ)*((B/M)^2+(e/δ)^2) ∧
      ∀ z ∈ W, |‖∑ j, z j • G j‖^2 - ‖∑ j, z j • P j‖^2| ≤
        δ*(2*M+δ)*‖z‖^2 := by
  obtain ⟨V, hVdim, hV⟩ := column_norm_subspace G hM hG
  obtain ⟨D, hDdim, hD⟩ := column_norm_subspace (fun j => G j-P j) hδ he
  refine ⟨V ⊓ D, ?_, ?_⟩
  · have hdim : Module.finrank ℂ (_ ⧸ V ⊓ D) ≤
        Module.finrank ℂ (_ ⧸ V) + Module.finrank ℂ (_ ⧸ D) := by
      have h₁ := V.finrank_quotient_add_finrank
      have h₂ := D.finrank_quotient_add_finrank
      have h₃ := (V ⊓ D).finrank_quotient_add_finrank
      have h₄ := V.finrank_sup_add_finrank_inf_eq D
      have h₅ := (V ⊔ D).finrank_le
      omega
    rw [mul_add]
    exact (by exact_mod_cast hdim : (Module.finrank ℂ (_ ⧸ V ⊓ D):ℝ) ≤ _).trans
      (add_le_add hVdim hDdim)
  · intro z hz
    let g := ∑ j, z j • G j
    let p := ∑ j, z j • P j
    have hg : ‖g‖ ≤ M*‖z‖ := hV z hz.1
    have hgp : ‖g-p‖ ≤ δ*‖z‖ := by
      simpa only [g, p, smul_sub, sum_sub_distrib] using hD z hz.2
    have hdiff : |‖g‖-‖p‖| ≤ δ*‖z‖ := (abs_norm_sub_norm_le g p).trans hgp
    have hsum : ‖g‖+‖p‖ ≤ (2*M+δ)*‖z‖ := by
      rw [add_mul]
      linarith only [hg, (abs_le.mp hdiff).1]
    change |‖g‖^2-‖p‖^2| ≤ _
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg g) (norm_nonneg p))]
    calc
      _ ≤ ((2*M+δ)*‖z‖)*(δ*‖z‖) :=
        mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.bulk_gram_transfer

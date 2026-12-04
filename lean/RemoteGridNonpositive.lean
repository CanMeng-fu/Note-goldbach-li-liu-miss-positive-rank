import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

noncomputable section
open Finset Matrix Complex
open scoped InnerProductSpace ComplexConjugate

namespace LiLiuRemoteSelberg

private abbrev Grid (r : ℕ) := EuclideanSpace ℂ (Fin r)

private theorem grid_hermitian_form {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (z : Grid r) :
    (inner ℂ z ((Aᵀ + Aᵀᴴ).toEuclideanLin z)).re =
      2 * (∑ i, ∑ j, z i * conj (z j) * A i j).re := by
  have he : (∑ i, ∑ j, z i * conj (z j) * A i j) = inner ℂ z (Aᵀ.toEuclideanLin z) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change _ = dotProduct (star z.ofLp) (Aᵀ *ᵥ z.ofLp)
    rw [dot_mulVec_eq_sum_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [Pi.star_apply, Complex.star_def, transpose_apply]
    ring
  have hsym : (inner ℂ (Aᵀ.toEuclideanLin z) z).re = (inner ℂ z (Aᵀ.toEuclideanLin z)).re := by
    rw [← inner_conj_symm (𝕜 := ℂ) z (Aᵀ.toEuclideanLin z)]
    rfl
  change (inner ℂ z ((toLpLin 2 2) (Aᵀ + Aᵀᴴ) z)).re = _
  rw [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re, he]
  change _ + (inner ℂ z (Aᵀᴴ.toEuclideanLin z)).re = _
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hsym, two_mul]

private theorem grid_diagonal_form {r : ℕ} {S : Matrix (Fin r) (Fin r) ℂ}
    (h : S.IsHermitian) (z : Grid r) :
    (inner ℂ z (S.toEuclideanLin z)).re =
      ∑ i, ‖h.eigenvectorBasis.repr z i‖^2 * h.eigenvalues i := by
  let b := h.eigenvectorBasis
  let x := b.repr z
  have hx : ∑ i, x i • b i = z := b.sum_repr z
  have he (i : Fin r) : S.toEuclideanLin (b i) = (h.eigenvalues i : ℂ) • b i := by
    apply PiLp.ext
    intro j
    exact congrFun (h.mulVec_eigenvectorBasis i) j
  have hs : S.toEuclideanLin z = ∑ i, (x i * (h.eigenvalues i : ℂ)) • b i := by
    conv_lhs => rw [← hx, map_sum]
    simp only [map_smul, he, smul_smul]
  have hm (w : ℂ) (t : ℝ) : (conj w * (w * (t:ℂ))).re = ‖w‖^2 * t := by
    rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  have hh := congrArg (fun w => inner ℂ w (∑ i, (x i * (h.eigenvalues i : ℂ)) • b i)) hx.symm
  rw [hs, hh, b.orthonormal.inner_sum]
  change (∑ i, conj (x i) * (x i * (h.eigenvalues i : ℂ))).re = _
  simp only [Complex.re_sum, hm, x, b]

private def grid_omit {r : ℕ} (b : OrthonormalBasis (Fin r) ℂ (Grid r))
    (D : Finset (Fin r)) : Submodule ℂ (Grid r) :=
  (Submodule.span ℂ (Set.range fun i : D => b i.1))ᗮ

private theorem grid_omit_codim {r : ℕ} (b : OrthonormalBasis (Fin r) ℂ (Grid r))
    (D : Finset (Fin r)) : Module.finrank ℂ (Grid r ⧸ grid_omit b D) = D.card := by
  let V := Submodule.span ℂ (Set.range fun i : D => b i.1)
  have hl : LinearIndependent ℂ (fun i : D => b i.1) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hv : Module.finrank ℂ V = D.card := by simpa [V] using finrank_span_eq_card hl
  have ha := V.finrank_add_finrank_orthogonal
  have hb := Vᗮ.finrank_quotient_add_finrank
  change Module.finrank ℂ (_ ⧸ Vᗮ) = _
  omega

private theorem grid_omit_zero {r : ℕ} {b : OrthonormalBasis (Fin r) ℂ (Grid r)}
    {D : Finset (Fin r)} {z : Grid r} (hz : z ∈ grid_omit b D) {i : Fin r} (hi : i ∈ D) :
    b.repr z i = 0 :=
  (b.repr_apply_apply z i).trans (hz (b i) (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))

/-- Inertia of the real part of an arbitrary finite complex matrix form, over complex subspaces. -/
theorem grid_inertia_dichotomy {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (k : ℕ) :
    (∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)), k ≤ Module.finrank ℂ V ∧
      ∀ z ∈ V, z ≠ 0 → 0 < (∑ i, ∑ j, z i * conj (z j) * A i j).re) ∨
    (∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V) < k ∧
      ∀ z ∈ V, (∑ i, ∑ j, z i * conj (z j) * A i j).re ≤ 0) := by
  classical
  let S := Aᵀ + Aᵀᴴ
  have h : S.IsHermitian := by
    change (Aᵀ + Aᵀᴴ)ᴴ = _
    rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  let b := h.eigenvectorBasis
  let D := univ.filter (fun i => 0 < h.eigenvalues i)
  have henergy (z : Grid r) :
      2 * (∑ i, ∑ j, z i * conj (z j) * A i j).re =
        ∑ i, ‖b.repr z i‖^2 * h.eigenvalues i :=
    (grid_hermitian_form A z).symm.trans (grid_diagonal_form h z)
  by_cases hk : k ≤ D.card
  · left
    refine ⟨grid_omit b Dᶜ, ?_, ?_⟩
    · have hdim : Module.finrank ℂ (Grid r) = r := by simp [Grid]
      have ha : Dᶜ.card + Module.finrank ℂ (grid_omit b Dᶜ) = r := by
        rw [← grid_omit_codim b Dᶜ, (grid_omit b Dᶜ).finrank_quotient_add_finrank, hdim]
      have hc := D.card_compl_add_card
      rw [Fintype.card_fin] at hc
      exact hk.trans_eq ((Nat.add_left_cancel (ha.trans hc.symm)).symm)
    · intro z hz hn
      have hi : ∃ i, b.repr z i ≠ 0 := by
        by_contra! ha
        apply hn
        apply b.repr.injective
        apply PiLp.ext
        intro i
        simpa using ha i
      obtain ⟨i,hi⟩ := hi
      have hip : i ∈ D := by
        by_contra hc
        exact hi (grid_omit_zero hz (mem_compl.mpr hc))
      have hpos : 0 < ∑ j, ‖b.repr z j‖^2 * h.eigenvalues j := by
        apply sum_pos'
        · intro j _
          by_cases hj : j ∈ D
          · exact mul_nonneg (sq_nonneg _) (mem_filter.mp hj).2.le
          · simp [grid_omit_zero hz (mem_compl.mpr hj)]
        · exact ⟨i, mem_univ _, mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))
            (mem_filter.mp hip).2⟩
      linarith [henergy z]
  · right
    refine ⟨grid_omit b D, by rwa [grid_omit_codim, lt_iff_not_ge], ?_⟩
    intro z hz
    have hnp : ∑ i, ‖b.repr z i‖^2 * h.eigenvalues i ≤ 0 := by
      apply sum_nonpos
      intro i _
      by_cases hi : i ∈ D
      · simp [grid_omit_zero hz hi]
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt fun e =>
          hi (mem_filter.mpr ⟨mem_univ _,e⟩))
    linarith [henergy z]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.grid_inertia_dichotomy

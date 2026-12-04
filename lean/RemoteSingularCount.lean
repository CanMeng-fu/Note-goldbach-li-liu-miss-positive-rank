import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

noncomputable section
open Matrix Complex
open scoped InnerProductSpace ComplexConjugate

namespace LiLiuRemoteSingular

variable {ι : Type*} [Fintype ι] {r : ℕ}

def largeDirections (E : Matrix ι (Fin r) ℂ) (η : ℝ) : Finset (Fin r) :=
  Finset.univ.filter fun i => η^2 ≤ (isHermitian_conjTranspose_mul_self E).eigenvalues i

/-- The squared threshold times its singular value count is bounded by the squared
entry mass. Singular values at exactly the threshold are included. -/
theorem largeDirections_mass_le (E : Matrix ι (Fin r) ℂ) (η : ℝ) :
    ((largeDirections E η).card:ℝ) * η^2 ≤ ∑ j, ∑ l, ‖E l j‖^2 := by
  classical
  let h := isHermitian_conjTranspose_mul_self E
  have ht : (∑ i, h.eigenvalues i) = ∑ j, ∑ l, ‖E l j‖^2 := by
    have hc := congrArg Complex.re h.trace_eq_sum_eigenvalues.symm
    simpa only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow] using hc
  calc
    _ = ∑ i ∈ largeDirections E η, η^2 := by simp
    _ ≤ ∑ i ∈ largeDirections E η, h.eigenvalues i :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, h.eigenvalues i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        eigenvalues_conjTranspose_mul_self_nonneg E i
    _ = _ := ht

/-- The directions left after removing the large right singular vectors. -/
def smallSubspace (E : Matrix ι (Fin r) ℂ) (η : ℝ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin r)) :=
  (Submodule.span ℂ (Set.range fun i : largeDirections E η =>
    (isHermitian_conjTranspose_mul_self E).eigenvectorBasis i.1))ᗮ

theorem smallSubspace_codim (E : Matrix ι (Fin r) ℂ) (η : ℝ) :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ smallSubspace E η) =
      (largeDirections E η).card := by
  classical
  let b := (isHermitian_conjTranspose_mul_self E).eigenvectorBasis
  let V := Submodule.span ℂ (Set.range fun i : largeDirections E η => b i.1)
  have hl : LinearIndependent ℂ (fun i : largeDirections E η => b i.1) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hv : Module.finrank ℂ V = (largeDirections E η).card := by
    simpa [V] using finrank_span_eq_card hl
  have ha := V.finrank_add_finrank_orthogonal
  have hb := Vᗮ.finrank_quotient_add_finrank
  change Module.finrank ℂ (_ ⧸ Vᗮ) = _
  omega

set_option maxRecDepth 5000 in
theorem smallSubspace_norm_le (E : Matrix ι (Fin r) ℂ) {η : ℝ} (hη : 0 ≤ η)
    {z : EuclideanSpace ℂ (Fin r)} (hz : z ∈ smallSubspace E η) :
    ‖E.toEuclideanLin z‖ ≤ η*‖z‖ := by
  classical
  let S := Eᴴ * E
  let h := isHermitian_conjTranspose_mul_self E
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
  have hinner : inner ℂ (E.toEuclideanLin z) (E.toEuclideanLin z) =
      inner ℂ z (S.toEuclideanLin z) := by
    change _ = inner ℂ z (toLpLin 2 2 (Eᴴ * E) z)
    rw [toLpLin_mul_same]
    change _ = inner ℂ z (Eᴴ.toEuclideanLin (E.toEuclideanLin z))
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hm (w : ℂ) (t : ℝ) :
      (conj w * (w * (t:ℂ))).re = ‖w‖^2 * t := by
    rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  have henergy : ‖E.toEuclideanLin z‖^2 = ∑ i, ‖x i‖^2 * h.eigenvalues i := by
    have hh := congrArg (fun w => inner ℂ w (∑ i, (x i * (h.eigenvalues i : ℂ)) • b i)) hx.symm
    rw [norm_sq_eq_re_inner (𝕜:=ℂ), hinner, hs, hh, b.orthonormal.inner_sum]
    change (∑ i, conj (x i) * (x i * (h.eigenvalues i : ℂ))).re = _
    simp only [Complex.re_sum, hm]
  have hcoords : (∑ i, ‖x i‖^2) = ‖z‖^2 := by
    rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
  have hb (i : Fin r) (hi : i ∈ largeDirections E η) : x i = 0 := by
    have hmemb : b i ∈ Submodule.span ℂ (Set.range fun j : largeDirections E η => b j.1) :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    change z ∈ (Submodule.span ℂ (Set.range fun j : largeDirections E η => b j.1))ᗮ at hz
    exact (b.repr_apply_apply z i).trans (hz (b i) hmemb)
  have hsq : ‖E.toEuclideanLin z‖^2 ≤ (η*‖z‖)^2 := by
    rw [henergy, mul_pow, ← hcoords, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ largeDirections E η
    · simp [hb i hi]
    · have hi' : h.eigenvalues i ≤ η^2 :=
        le_of_lt (lt_of_not_ge fun hn => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      simpa only [mul_comm (η^2)] using mul_le_mul_of_nonneg_left hi' (sq_nonneg ‖x i‖)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη (norm_nonneg _))).mp hsq

end LiLiuRemoteSingular

#print axioms LiLiuRemoteSingular.largeDirections_mass_le
#print axioms LiLiuRemoteSingular.smallSubspace_codim
#print axioms LiLiuRemoteSingular.smallSubspace_norm_le

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Matrix Finset
open scoped Matrix

namespace LiLiuRemoteGrid

/-- The trace of the Gram matrix is the sum of the squared entry norms. -/
theorem trace_conjTranspose_mul_eq_sum {r : ℕ} (E : Matrix (Fin r) (Fin r) ℂ) :
    (Eᴴ * E).trace = ((∑ i, ∑ j, ‖E i j‖^2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The eigenvalue indices include multiplicities, including those of zero. -/
theorem sum_eigenvalues_sq_eq_entry_sum {r : ℕ} {E : Matrix (Fin r) (Fin r) ℂ}
    (hE : E.IsHermitian) :
    (∑ i, hE.eigenvalues i ^ 2) = ∑ i, ∑ j, ‖E i j‖^2 := by
  have htrace : (E^2).trace = ∑ i, ((hE.eigenvalues i : ℂ) ^ 2) := by
    conv_lhs => rw [hE.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow,
      Matrix.trace_diagonal]
    rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← trace_conjTranspose_mul_eq_sum, hE.eq, ← sq, htrace]
  simp

/-- The squared-entry budget bounds the count of eigenvalues meeting an absolute threshold. -/
theorem card_abs_eigenvalues_mul_sq_le {r : ℕ} {E : Matrix (Fin r) (Fin r) ℂ}
    (hE : E.IsHermitian) {δ : ℝ} (hδ : 0 < δ) :
    ((univ.filter (fun j => δ ≤ |hE.eigenvalues j|)).card : ℝ) * δ^2 ≤
      ∑ i, ∑ j, ‖E i j‖^2 := by
  classical
  let S := univ.filter (fun j => δ ≤ |hE.eigenvalues j|)
  calc
    (S.card : ℝ) * δ^2 = ∑ _i ∈ S, δ^2 := by simp
    _ ≤ ∑ i ∈ S, hE.eigenvalues i ^ 2 := by
      apply sum_le_sum
      intro i hi
      simpa using pow_le_pow_left₀ hδ.le (mem_filter.mp hi).2 2
    _ ≤ ∑ i, hE.eigenvalues i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
    _ = _ := sum_eigenvalues_sq_eq_entry_sum hE

end LiLiuRemoteGrid

#print axioms LiLiuRemoteGrid.trace_conjTranspose_mul_eq_sum
#print axioms LiLiuRemoteGrid.sum_eigenvalues_sq_eq_entry_sum
#print axioms LiLiuRemoteGrid.card_abs_eigenvalues_mul_sq_le

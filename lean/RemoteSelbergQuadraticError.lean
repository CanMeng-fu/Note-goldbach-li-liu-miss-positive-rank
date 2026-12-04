import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Entrywise errors control the real quadratic form with phase z_i conjugate(z_j). -/
theorem quadratic_entry_error_le {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ i j, ‖A i j - B i j‖ ≤ ε)
    (z : EuclideanSpace ℂ (Fin r)) :
    |(∑ i, ∑ j, z i * conj (z j) * A i j).re -
      (∑ i, ∑ j, z i * conj (z j) * B i j).re| ≤ (r:ℝ)*ε*‖z‖^2 := by
  let L := ∑ i, ‖z i‖
  have hsq : L^2 ≤ (r:ℝ)*‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [L] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1:ℝ)) (fun i => ‖z i‖)
  have hs : (∑ i, ∑ j, z i * conj (z j) * A i j) - (∑ i, ∑ j, z i * conj (z j) * B i j) =
      ∑ i, ∑ j, z i * conj (z j) * (A i j - B i j) := by
    simp only [mul_sub, sum_sub_distrib]
  rw [← Complex.sub_re, hs]
  apply (Complex.abs_re_le_norm _).trans
  calc
    _ ≤ ∑ i, ∑ j, ‖z i‖ * ‖z j‖ * ε := by
      apply (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      apply (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (he i j) (by positivity)
    _ = L^2 * ε := by
      simp only [L, sq, sum_mul, mul_sum]
      rw [sum_comm]
    _ ≤ ((r:ℝ)*‖z‖^2)*ε := mul_le_mul_of_nonneg_right hsq hε
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.quadratic_entry_error_le

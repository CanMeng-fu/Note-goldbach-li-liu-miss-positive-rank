import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

namespace LiLiuPositiveRank

open Matrix

/-- A strictly positive bound for the spectrum expressed only in terms
of the entries. This also gives the bound 1 for the empty matrix. -/
theorem eigenvalues_le_entry_sum_budget {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) :
    0 < 1 + ∑ j, ∑ k, |B j k| ∧
      ∀ i, hB.eigenvalues i ≤ 1 + ∑ j, ∑ k, |B j k| := by
  have hn : 0 ≤ ∑ j, ∑ k, |B j k| :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ⟨by linarith, ?_⟩
  intro i
  let e := hB.eigenvectorBasis i
  have hb (j : Fin n) : |e j| ≤ 1 := by
    have h := PiLp.norm_apply_le e j
    rw [show ‖e‖ = 1 from hB.eigenvectorBasis.orthonormal.1 i, Real.norm_eq_abs] at h
    exact h
  have hval : hB.eigenvalues i = dotProduct (⇑e) (B.mulVec e) := by
    simpa [e] using hB.eigenvalues_eq i
  rw [hval, Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  calc
    e j * B j k * e k ≤ |e j * B j k * e k| := le_abs_self _
    _ = |e j| * |B j k| * |e k| := by simp only [abs_mul]
    _ ≤ 1 * |B j k| * 1 := by gcongr <;> apply hb
    _ = |B j k| := by ring

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.eigenvalues_le_entry_sum_budget

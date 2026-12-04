import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace LiLiuPositiveRank

open Matrix

theorem trace_pow_eq_sum_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (j : ℕ) :
    (A ^ j).trace = ∑ i, hA.eigenvalues i ^ j := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  rfl

/-- A positive eigenvalue indexed with multiplicity contributes one real
direction. The test space uses ordinary coordinate functions. -/
theorem positive_tests_of_eigenindices {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (ix : Fin m → Fin n) (hinj : Function.Injective ix)
    (hpos : ∀ i, 0 < hA.eigenvalues (ix i)) :
    ∃ L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ), Function.Injective L ∧
      ∀ x, x ≠ 0 → 0 < dotProduct (L x) (A.mulVec (L x)) := by
  classical
  let v (i : Fin m) : Fin n → ℝ := ⇑(hA.eigenvectorBasis (ix i))
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    ∑ i, (LinearMap.proj i).smulRight (v i)
  have hL (x) : L x = ∑ i, x i • v i := by simp [L, LinearMap.sum_apply]
  have horth (i j : Fin m) : dotProduct (v i) (v j) = if i = j then 1 else 0 := by
    have hab := (orthonormal_iff_ite.mp (hA.eigenvectorBasis.orthonormal.comp ix hinj)) j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hab
    simpa [v, eq_comm] using hab
  have he (i) : A.mulVec (v i) = hA.eigenvalues (ix i) • v i :=
    hA.mulVec_eigenvectorBasis (ix i)
  have hquad (x) : dotProduct (L x) (A.mulVec (L x)) = ∑ i, x i ^ 2 * hA.eigenvalues (ix i) := by
    rw [hL, Matrix.mulVec_sum, sum_dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp only [dotProduct_sum, Matrix.mulVec_smul, he, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring
  have hstrict (x) (hx : x ≠ 0) : 0 < dotProduct (L x) (A.mulVec (L x)) := by
    rw [hquad]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hall
      exact hx (funext hall)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (hpos j).le)
      ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hi) (hpos i)⟩
  refine ⟨L, LinearMap.ker_eq_bot.mp ?_, hstrict⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hne
  have h := hstrict x hne
  simp [LinearMap.mem_ker.mp hx] at h

theorem positive_tests_of_eigenvalue_count {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian)
    (hcard : m ≤ (Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card) :
    ∃ L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ), Function.Injective L ∧
      ∀ x, x ≠ 0 → 0 < dotProduct (L x) (A.mulVec (L x)) := by
  let S := Finset.univ.filter (fun i => 0 < hA.eigenvalues i)
  let ix := S.orderEmbOfCardLe hcard
  exact positive_tests_of_eigenindices hA ix ix.injective
    (fun i => (Finset.mem_filter.mp (S.orderEmbOfCardLe_mem hcard i)).2)

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.trace_pow_eq_sum_eigenvalues
#print axioms LiLiuPositiveRank.positive_tests_of_eigenvalue_count

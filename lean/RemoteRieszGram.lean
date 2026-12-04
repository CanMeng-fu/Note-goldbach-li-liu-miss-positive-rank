import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset

namespace LiLiuRemoteReflection

/-- Perturbing each of r sample vectors by at most ε changes the squared synthesis norm
by at most r ε (2B+ε) times the squared Euclidean coefficient norm. -/
theorem gram_perturbation_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {r : ℕ} (a b : Fin r → H) {B ε : ℝ} (ha : ∀ i, ‖a i‖ ≤ B)
    (hab : ∀ i, ‖a i - b i‖ ≤ ε) (z : EuclideanSpace ℂ (Fin r)) :
    |‖∑ i, z i • a i‖^2 - ‖∑ i, z i • b i‖^2| ≤ (r : ℝ)*ε*(2*B+ε)*‖z‖^2 := by
  classical
  by_cases hr : r = 0
  · subst r
    simp
  have i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hB := (norm_nonneg _).trans (ha i₀)
  have hε := (norm_nonneg _).trans (hab i₀)
  let L := ∑ i, ‖z i‖
  let A := ∑ i, z i • a i
  let D := ∑ i, z i • b i
  have hL : 0 ≤ L := sum_nonneg fun i _ => norm_nonneg _
  have hLsq : L^2 ≤ (r:ℝ)*‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [L] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1:ℝ)) (fun i => ‖z i‖)
  have bound (v : Fin r → H) {C : ℝ} (hc : ∀ i, ‖v i‖ ≤ C) :
      ‖∑ i, z i • v i‖ ≤ L*C := by
    rw [show L*C = ∑ i, ‖z i‖*C from sum_mul ..]
    apply (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)
  have hA : ‖A‖ ≤ L*B := bound a ha
  have hDif : ‖A-D‖ ≤ L*ε := by
    simpa [A,D,smul_sub,sum_sub_distrib] using bound (fun i => a i-b i) hab
  have hNorm : |‖A‖-‖D‖| ≤ L*ε := (abs_norm_sub_norm_le A D).trans hDif
  have hSum : ‖A‖+‖D‖ ≤ L*(2*B+ε) := by linarith only [hA,(abs_le.mp hNorm).1]
  change |‖A‖^2-‖D‖^2| ≤ _
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg A) (norm_nonneg D))]
  rw [mul_comm (‖A‖+‖D‖)]
  calc
    _ ≤ (L*ε)*(L*(2*B+ε)) := mul_le_mul hNorm hSum
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hL hε)
    _ = L^2*(ε*(2*B+ε)) := by ring
    _ ≤ ((r:ℝ)*‖z‖^2)*(ε*(2*B+ε)) := mul_le_mul_of_nonneg_right hLsq (by positivity)
    _ = _ := by ring

end LiLiuRemoteReflection

#print axioms LiLiuRemoteReflection.gram_perturbation_le

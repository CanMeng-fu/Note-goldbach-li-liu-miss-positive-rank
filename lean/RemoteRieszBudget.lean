import RemoteRieszFiniteStability

noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate

namespace LiLiuRemoteRiesz

def coefficientBound {k m : ℕ} (w : Fin k → Fin m → ℂ) (j : Fin m) : ℝ :=
  ∑ i, ‖w i j‖

/-- A coefficient-independent budget for every unit vector in the given test family. -/
def formBudget {k m : ℕ} (w : Fin k → Fin m → ℂ) (R : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, (coefficientBound w i * coefficientBound w j) * R i j

theorem abs_kernelQuadratic_sub_le {k m : ℕ} {A B : Fin m → Fin m → ℂ}
    {R : Fin m → Fin m → ℝ} (h : ∀ i j, ‖A i j-B i j‖ ≤ R i j)
    (w : Fin k → Fin m → ℂ) (x : Fin k → ℂ) (hx : ‖x‖ = 1) :
    |kernelQuadratic A w x - kernelQuadratic B w x| ≤ formBudget w R := by
  let z := combinedCoefficients w x
  have hcoeff (j : Fin m) : ‖z j‖ ≤ coefficientBound w j := calc
    _ ≤ ∑ i, ‖x i * w i j‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm x i).trans hx.le)
  have he : kernelQuadratic A w x - kernelQuadratic B w x =
      (∑ i, ∑ j, conj (z i)*z j*(A i j-B i j)).re := by
    simp only [kernelQuadratic, mul_sub, sum_sub_distrib, Complex.sub_re, z]
  rw [he]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have hc (l : Fin m) : 0 ≤ coefficientBound w l := (norm_nonneg _).trans (hcoeff l)
  exact mul_le_mul (mul_le_mul (hcoeff i) (hcoeff j) (norm_nonneg _) (hc i))
    (h i j) (norm_nonneg _) (mul_nonneg (hc i) (hc j))

theorem formBudget_tendsto_zero {k m : ℕ} (w : Fin k → Fin m → ℂ)
    {R : ℕ → Fin m → Fin m → ℝ} (h : ∀ i j, Tendsto (fun n => R n i j) atTop (𝓝 0)) :
    Tendsto (fun n => formBudget w (R n)) atTop (𝓝 0) := by
  unfold formBudget
  convert tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ (fun j _ =>
    (h i j).const_mul (coefficientBound w i * coefficientBound w j))) using 1; simp

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.abs_kernelQuadratic_sub_le
#print axioms LiLiuRemoteRiesz.formBudget_tendsto_zero

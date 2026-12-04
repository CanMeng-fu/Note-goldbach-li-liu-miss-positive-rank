import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset
open scoped ComplexConjugate

namespace LiLiuRemoteReflection

variable {α ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite sum of outer products of the two sample vectors. -/
noncomputable def reflectionMatrix (S : Finset α) (w : α → ℝ)
    (f : α → EuclideanSpace ℂ ι) (g : α → EuclideanSpace ℂ κ) : Matrix ι κ ℂ :=
  fun i j => ∑ n ∈ S, (w n : ℂ) * f n i * conj (g n j)

private theorem pairing_eq (S : Finset α) (w : α → ℝ) (f : α → EuclideanSpace ℂ ι)
    (g : α → EuclideanSpace ℂ κ) (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    (∑ i, ∑ j, conj (x i) * reflectionMatrix S w f g i j * y j) =
      ∑ n ∈ S, (w n : ℂ) * inner ℂ x (f n) * inner ℂ (g n) y := by
  classical
  simp only [reflectionMatrix, PiLp.inner_apply, RCLike.inner_apply, sum_mul, mul_sum]
  simp_rw [sum_comm (s := (univ : Finset κ)) (t := S)]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι))]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Each atom contributes at most its weight times the product of its two Euclidean norms. -/
theorem norm_pairing_le (S : Finset α) (w : α → ℝ) (hw : ∀ n ∈ S, 0 ≤ w n)
    (f : α → EuclideanSpace ℂ ι) (g : α → EuclideanSpace ℂ κ)
    (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    ‖∑ i, ∑ j, conj (x i) * reflectionMatrix S w f g i j * y j‖ ≤
      (∑ n ∈ S, w n * ‖f n‖ * ‖g n‖) * ‖x‖ * ‖y‖ := by
  rw [pairing_eq]
  simp only [sum_mul]
  refine (norm_sum_le S _).trans (sum_le_sum fun n hn => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n hn)]
  calc
    _ ≤ w n * (‖x‖ * ‖f n‖) * (‖g n‖ * ‖y‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hw n hn))
        (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity [hw n hn])
    _ = _ := by ring

/-- A uniform bound on the product of the two atom norms costs just the total atom mass. -/
theorem norm_pairing_le_of_product_bound (S : Finset α) (w : α → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n) (f : α → EuclideanSpace ℂ ι) (g : α → EuclideanSpace ℂ κ)
    (B : ℝ) (hB : ∀ n ∈ S, ‖f n‖ * ‖g n‖ ≤ B)
    (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    ‖∑ i, ∑ j, conj (x i) * reflectionMatrix S w f g i j * y j‖ ≤
      (∑ n ∈ S, w n) * B * ‖x‖ * ‖y‖ := by
  apply (norm_pairing_le S w hw f g x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg y)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
  rw [sum_mul]
  exact sum_le_sum fun n hn => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB n hn) (hw n hn)

theorem norm_pairing_le_of_norm_bounds (S : Finset α) (w : α → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n) (f : α → EuclideanSpace ℂ ι) (g : α → EuclideanSpace ℂ κ)
    {A B : ℝ} (hf : ∀ n ∈ S, ‖f n‖ ≤ A) (hg : ∀ n ∈ S, ‖g n‖ ≤ B)
    (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    ‖∑ i, ∑ j, conj (x i) * reflectionMatrix S w f g i j * y j‖ ≤
      (∑ n ∈ S, w n) * (A * B) * ‖x‖ * ‖y‖ :=
  norm_pairing_le_of_product_bound S w hw f g (A * B)
    (fun n hn => mul_le_mul (hf n hn) (hg n hn) (norm_nonneg _) ((norm_nonneg _).trans (hf n hn))) x y

end LiLiuRemoteReflection

#print axioms LiLiuRemoteReflection.norm_pairing_le
#print axioms LiLiuRemoteReflection.norm_pairing_le_of_product_bound
#print axioms LiLiuRemoteReflection.norm_pairing_le_of_norm_bounds

import SingularPrefixSquare

namespace LiLiuShellMoment

open Finset Conjectures.Goldbach.ShiftPairSieve.Foundation LiLiuPositiveRank

private theorem shifted_prefix (s : Finset ℕ) (f : ℕ → ℕ) (M : ℕ)
    (hinj : Set.InjOn f (↑s : Set ℕ))
    (hrange : ∀ j ∈ s, f j ∈ Icc 1 M) :
    (∑ j ∈ s, CentralSelberg.singular (f j)^2) ≤ 4 * (M : ℝ) := by
  rw [← sum_image (f := fun q => CentralSelberg.singular q ^ 2) hinj]
  apply le_trans _ (singular_prefix_square_le_four M)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact hrange j hj
  · intros
    exact sq_nonneg _

/-- The two possible shift signs, with both orderings of a nonzero difference.
The short interval starts at J. Its longer index controls both endpoints. -/
noncomputable def row (i J : ℕ) : ℝ :=
    (∑ j ∈ Ico J (2*J), CentralSelberg.singular (i+j)^2) +
    (∑ j ∈ (Ico J (2*J)).filter (i < ·), CentralSelberg.singular (j-i)^2) +
    (∑ j ∈ (Ico J (2*J)).filter (· < i), CentralSelberg.singular (i-j)^2)

theorem row_bound {i J : ℕ} (hi : i ≤ 2*J) : row i J ≤ 32*(J : ℝ) := by
  have hp := shifted_prefix (Ico J (2*J)) (fun j => i+j) (4*J)
    (by intro a _ b _ he; simpa using he) (by
      intro j hj
      obtain ⟨lo,up⟩ := mem_Ico.mp hj
      exact mem_Icc.mpr (by omega))
  have hr := shifted_prefix ((Ico J (2*J)).filter (i < ·)) (fun j => j-i) (2*J)
    (by intro a ha b hb he; have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; dsimp at he; omega)
    (by intro j hj; obtain ⟨h,g⟩ := mem_filter.mp hj; have := (mem_Ico.mp h).2; exact mem_Icc.mpr (by omega))
  have hl := shifted_prefix ((Ico J (2*J)).filter (· < i)) (fun j => i-j) (2*J)
    (by intro a ha b hb he; have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; dsimp at he; omega)
    (by intro j hj; have := (mem_filter.mp hj).2; exact mem_Icc.mpr (by omega))
  unfold row
  push_cast at hp hr hl
  linarith

/-- The arithmetic constant is averaged over both layer indices, independently of all
prime factors of the individual shifts. The diagonal shift zero is excluded. -/
theorem dyadic_rectangle {I J : ℕ} (h : I ≤ J) :
    (∑ i ∈ Ico I (2*I), row i J) ≤ 32*(I : ℝ)*J := by
  calc
    _ ≤ ∑ _i ∈ Ico I (2*I), 32*(J : ℝ) := by
      apply sum_le_sum
      intro i hi
      have := (mem_Ico.mp hi).2
      exact row_bound (by omega)
    _ = _ := by
      rw [sum_const, Nat.card_Ico, show 2*I-I=I by omega, nsmul_eq_mul]
      ring

end LiLiuShellMoment

#print axioms LiLiuShellMoment.row_bound
#print axioms LiLiuShellMoment.dyadic_rectangle

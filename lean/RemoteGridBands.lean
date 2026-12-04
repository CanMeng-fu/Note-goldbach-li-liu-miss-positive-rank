import Mathlib

open Finset

namespace LiLiuRemoteGrid

private theorem row_bound {r : ℕ} (i : Fin r) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    ∑ j : Fin r, g (Nat.dist i.val j.val) ≤ 2 * (∑ m ∈ range r, g m) := by
  let d (j : Fin r) := Nat.dist i.val j.val
  let side (P : Fin r → Prop) [DecidablePred P] := univ.filter P
  have bound (P : Fin r → Prop) [DecidablePred P] (hj : Set.InjOn d (side P)) :
      ∑ j ∈ side P, g (d j) ≤ ∑ m ∈ range r, g m := by
    apply sum_le_sum_of_injOn d hj
    · intro m hm
      obtain ⟨j, _, rfl⟩ := mem_image.mp hm
      apply mem_range.mpr
      dsimp [d, Nat.dist]
      have := i.isLt
      have := j.isLt
      omega
    · exact fun _ _ => le_rfl
    · exact fun m _ _ => hg m
  have left := bound (fun j => j.val ≤ i.val) (by
    intro a ha b hb hab
    apply Fin.ext
    obtain ha' : a.val ≤ i.val := (mem_filter.mp ha).2
    obtain hb' : b.val ≤ i.val := (mem_filter.mp hb).2
    dsimp [d,Nat.dist] at hab
    omega)
  have right := bound (fun j => ¬j.val ≤ i.val) (by
    intro a ha b hb hab
    apply Fin.ext
    obtain ha' : ¬a.val ≤ i.val := (mem_filter.mp ha).2
    obtain hb' : ¬b.val ≤ i.val := (mem_filter.mp hb).2
    dsimp [d,Nat.dist] at hab
    omega)
  change ∑ j : Fin r, g (d j) ≤ _
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin r => j.val ≤ i.val), two_mul]
  exact add_le_add left right

/-- Each row has at most two entries at any specified distance from the diagonal. -/
theorem sum_norm_sq_le_distance_bands {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m)
    (hA : ∀ i j, ‖A i j‖^2 ≤ g (Nat.dist i.val j.val)) :
    (∑ i, ∑ j, ‖A i j‖^2) ≤ 2*(r : ℝ)*(∑ m ∈ range r, g m) := by
  calc
    _ ≤ ∑ _i : Fin r, 2*(∑ m ∈ range r, g m) :=
      sum_le_sum fun i _ => (sum_le_sum fun j _ => hA i j).trans (row_bound i g hg)
    _ = _ := by simp; ring

end LiLiuRemoteGrid

#print axioms LiLiuRemoteGrid.sum_norm_sq_le_distance_bands

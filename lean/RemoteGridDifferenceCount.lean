import Mathlib

open Finset

namespace LiLiuRemoteSelberg

/-- Each pair of nonnegative grid indices has at least `r²` representations as
coordinate differences in the grid of twice the size. -/
theorem grid_difference_count (r : ℕ) (F : ℤ → ℤ → ℝ) (hf : ∀ a b, 0 ≤ F a b) :
    (r : ℝ)^2 * (∑ i : Fin r, ∑ j : Fin r, F i.val j.val) ≤
      ∑ a : Fin (2*r), ∑ b : Fin (2*r), ∑ d : Fin (2*r), ∑ e : Fin (2*r),
        F ((a.val : ℤ)-b.val) ((d.val : ℤ)-e.val) := by
  let move (i s : Fin r) : Fin (2*r) := ⟨i.val+s.val, by omega⟩
  let keep (s : Fin r) : Fin (2*r) := ⟨s.val, by omega⟩
  let embed : (Fin r × Fin r × Fin r × Fin r) ↪
      (Fin (2*r) × Fin (2*r) × Fin (2*r) × Fin (2*r)) :=
    ⟨fun (i,j,s,t) => (move i s, keep s, move j t, keep t), by
      rintro ⟨i,j,s,t⟩ ⟨i',j',s',t'⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq, move, keep] at h
      simp only [Prod.mk.injEq, Fin.ext_iff]
      omega⟩
  let val (x : Fin (2*r) × Fin (2*r) × Fin (2*r) × Fin (2*r)) :=
    F ((x.1.val : ℤ)-x.2.1.val) ((x.2.2.1.val : ℤ)-x.2.2.2.val)
  have hval (i j s t : Fin r) : val (embed (i,j,s,t)) = F i.val j.val := by
    change F (((i.val+s.val : ℕ) : ℤ)-s.val) (((j.val+t.val : ℕ) : ℤ)-t.val) = _
    simp
  calc
    _ = ∑ x : Fin r × Fin r × Fin r × Fin r, val (embed x) := by
      simp only [Fintype.sum_prod_type, hval, sum_const, card_univ, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul]
      simp only [sq, mul_sum, mul_assoc]
    _ = ∑ x ∈ univ.map embed, val x := (sum_map ..).symm
    _ ≤ ∑ x, val x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf _ _)
    _ = _ := by simp only [Fintype.sum_prod_type, val]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.grid_difference_count

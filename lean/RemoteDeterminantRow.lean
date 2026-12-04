import Mathlib.Data.Nat.ModEq
import RemoteReciprocalProgression

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def determinantRow (p j A M : ℕ) (b : ℤ) : Finset (ℕ × ℕ) :=
  ((Icc p A) ×ˢ (Icc 1 M)).filter fun x => (j : ℤ)*x.1 - (x.2 : ℤ)*p = b

theorem determinant_row_le_progression {p j : ℕ} (hp : 0 < p) (hc : j.Coprime p)
    (A M : ℕ) (b : ℤ) :
    ∃ a : ℕ, (∑ x ∈ determinantRow p j A M b, 1/(x.1 : ℝ)) ≤
      ∑ q ∈ (Icc p A).filter (fun q => q % p = a % p), 1/(q : ℝ) := by
  let S := determinantRow p j A M b
  have eqn {x : ℕ × ℕ} (hx : x ∈ S) : (j : ℤ)*x.1 - (x.2 : ℤ)*p = b :=
    (mem_filter.mp hx).2
  have unique : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    refine Prod.ext hxy ?_
    have he := (eqn hx).trans (eqn hy).symm
    rw [show x.1 = y.1 from hxy] at he
    have hmul : (x.2 : ℤ)*p = (y.2 : ℤ)*p := by linarith only [he]
    exact_mod_cast mul_right_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne') hmul
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy⟩ := hS
    refine ⟨y.1, ?_⟩
    have hsub : S.image Prod.fst ⊆ (Icc p A).filter (fun q => q % p = y.1 % p) := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
      refine mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hx).1).1, ?_⟩
      apply Nat.ModEq.cancel_left_of_coprime hc.symm
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨(y.2 : ℤ)-x.2, ?_⟩
      push_cast
      linear_combination (eqn hy) - (eqn hx)
    change (∑ x ∈ S, 1/(x.1 : ℝ)) ≤ _
    calc
      _ = ∑ q ∈ S.image Prod.fst, 1/(q : ℝ) := (sum_image unique).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  · refine ⟨0, ?_⟩
    change (∑ x ∈ S, 1/(x.1 : ℝ)) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hS, sum_empty]
    exact sum_nonneg (by intros; positivity)

theorem determinant_row_mass_le {p j : ℕ} (hp : 0 < p) (hc : j.Coprime p)
    (A M : ℕ) (b : ℤ) :
    (∑ x ∈ determinantRow p j A M b, 1/(x.1 : ℝ)) ≤ (1 + Real.log A)/(p : ℝ) := by
  obtain ⟨a, ha⟩ := determinant_row_le_progression hp hc A M b
  exact ha.trans (reciprocal_progression_le hp (a % p))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.determinant_row_le_progression
#print axioms LiLiuRemoteSelberg.determinant_row_mass_le

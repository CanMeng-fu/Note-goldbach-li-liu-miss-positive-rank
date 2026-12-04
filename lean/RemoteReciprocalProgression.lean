import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open Finset

namespace LiLiuRemoteSelberg

theorem reciprocal_progression_le {p A : ℕ} (hp : 1 ≤ p) (a : ℕ) :
    (∑ q ∈ (Icc p A).filter (fun q => q % p = a), 1/(q : ℝ)) ≤
      (1+Real.log A)/(p : ℝ) := by
  let S := (Icc p A).filter (fun q => q % p = a)
  let k (q : ℕ) := q/p
  have hk {q : ℕ} (hq : q ∈ S) : 1 ≤ k q :=
    Nat.div_pos (mem_Icc.mp (mem_filter.mp hq).1).1 hp
  have hinj : Set.InjOn k (S : Set ℕ) := by
    intro n hn m hm heq
    change n/p = m/p at heq
    calc
      n = n%p+p*(n/p) := (Nat.mod_add_div n p).symm
      _ = m%p+p*(m/p) := by rw [(mem_filter.mp hn).2,(mem_filter.mp hm).2,heq]
      _ = m := Nat.mod_add_div m p
  have hsub : S.image k ⊆ Icc 1 A := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨hk hq,(Nat.div_le_self q p).trans (mem_Icc.mp (mem_filter.mp hq).1).2⟩
  calc
    _ ≤ ∑ q ∈ S, (1/(k q : ℝ))/(p : ℝ) := by
      apply sum_le_sum
      intro q hq
      rw [div_div]
      apply one_div_le_one_div_of_le
      · exact mul_pos (Nat.cast_pos.mpr (hk hq)) (Nat.cast_pos.mpr hp)
      · exact_mod_cast Nat.div_mul_le_self q p
    _ = ∑ j ∈ S.image k, (1/(j : ℝ))/(p : ℝ) := by rw [sum_image hinj]
    _ ≤ ∑ j ∈ Icc 1 A, (1/(j : ℝ))/(p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ _ := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_le_one_add_log A

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reciprocal_progression_le

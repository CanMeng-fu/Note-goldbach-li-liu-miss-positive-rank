import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open Finset

namespace LiLiuRemoteSelberg

/-- A positive residue-class harmonic sum has one possible term with quotient
zero. Each positive quotient contributes at most its reciprocal divided by N. -/
theorem residue_harmonic_le {N Y X : ℕ} (hN : 0 < N) (hY : 1 ≤ Y) (_hYX : Y ≤ X)
    (a : ℕ) :
    (∑ n ∈ (Icc Y X).filter (fun n => n % N = a % N), 1/(n:ℝ)) ≤
      1/(Y:ℝ) + (1+Real.log X)/(N:ℝ) := by
  let S := (Icc Y X).filter (fun n => n % N = a % N)
  let q := fun n : ℕ => n / N
  let first := S.filter (fun n => q n = 0)
  let tail := S.filter (fun n => q n ≠ 0)
  have hfirst : ∑ n ∈ first, 1/(n:ℝ) ≤ 1/(Y:ℝ) := by
    have hsub : first ⊆ {a % N} := by
      intro n hn
      obtain ⟨hs,hq⟩ := mem_filter.mp hn
      have h := Nat.mod_add_div n N
      change n/N = 0 at hq
      simpa [hq,(mem_filter.mp hs).2] using h.symm
    calc
      _ ≤ ∑ _n ∈ first, 1/(Y:ℝ) := by
        apply sum_le_sum
        intro n hn
        exact one_div_le_one_div_of_le (by exact_mod_cast hY : 0 < (Y:ℝ))
          (by exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1)
      _ ≤ ∑ _n ∈ {a % N}, 1/(Y:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ = _ := by simp
  have hinj : Set.InjOn q (tail : Set ℕ) := by
    intro n hn m hm hqm
    have hnr := (mem_filter.mp (mem_filter.mp hn).1).2
    have hmr := (mem_filter.mp (mem_filter.mp hm).1).2
    change n/N = m/N at hqm
    calc
      n = n%N + N*(n/N) := (Nat.mod_add_div n N).symm
      _ = m%N + N*(m/N) := by rw [hnr,hmr,hqm]
      _ = m := Nat.mod_add_div m N
  have hsub : tail.image q ⊆ Icc 1 X := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hn).2,
      (Nat.div_le_self n N).trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2⟩
  have htail : ∑ n ∈ tail, 1/(n:ℝ) ≤ (1+Real.log X)/(N:ℝ) := by
    calc
      _ ≤ ∑ n ∈ tail, (1/(q n:ℝ))/(N:ℝ) := by
        apply sum_le_sum
        intro n hn
        rw [div_div]
        apply one_div_le_one_div_of_le
        · exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (mem_filter.mp hn).2)
            (by exact_mod_cast hN)
        · exact_mod_cast Nat.div_mul_le_self n N
      _ = ∑ j ∈ tail.image q, (1/(j:ℝ))/(N:ℝ) := by rw [sum_image hinj]
      _ ≤ ∑ j ∈ Icc 1 X, (1/(j:ℝ))/(N:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ _ := by
        rw [← sum_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
          using harmonic_le_one_add_log X
  have hsplit := sum_filter_add_sum_filter_not S (fun n => q n = 0) (fun n => 1/(n:ℝ))
  exact hsplit ▸ add_le_add hfirst htail

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.residue_harmonic_le

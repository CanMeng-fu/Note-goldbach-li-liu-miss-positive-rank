import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Finset

namespace LiLiuRemoteSelberg

theorem product_dyadic_cover {M : ℕ} {A B : ℝ} (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hzero : ∀ n : ℕ, (n : ℝ) ≤ A → g n = 0) (hB : 0 ≤ B)
    (hblock : ∀ j : ℕ, 2^j ≤ M → A ≤ 2 * ((2^j : ℕ) : ℝ) →
      (∑ n ∈ Ico (2^j) (2 * (2^j)), g n) ≤ B) :
    (∑ n ∈ Icc 1 M, g n) ≤ ((Nat.log 2 M : ℝ) + 1) * B := by
  let J := range (Nat.log 2 M + 1)
  let S := Icc 1 M
  have hj (n : ℕ) (hn : n ∈ S) : Nat.log 2 n ∈ J :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hn).2))
  have hmem (j n : ℕ) (hn : n ∈ S.filter (fun n => Nat.log 2 n = j)) :
      n ∈ Ico (2^j) (2 * (2^j)) := by
    obtain ⟨hnS, rfl⟩ := mem_filter.mp hn
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by have := (mem_Icc.mp hnS).1; omega),
      by simpa only [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩
  have hsum (j : ℕ) : (∑ n ∈ S with Nat.log 2 n = j, g n) ≤ B := by
    by_cases hM : 2^j ≤ M
    · by_cases hA : A ≤ 2 * ((2^j : ℕ) : ℝ)
      · exact (sum_le_sum_of_subset_of_nonneg (fun n hn => hmem j n hn)
          (fun n _ _ => hg n)).trans (hblock j hM hA)
      · rw [sum_eq_zero]
        · exact hB
        · intro n hn
          have htop := (mem_Ico.mp (hmem j n hn)).2
          have hnr : (n : ℝ) < 2 * ((2^j : ℕ) : ℝ) := by exact_mod_cast htop
          exact hzero n (by linarith)
    · rw [sum_eq_zero]
      · exact hB
      · intro n hn
        have hlo := (mem_Ico.mp (hmem j n hn)).1
        have hhi := (mem_Icc.mp (mem_filter.mp hn).1).2
        exact False.elim (hM (le_trans hlo hhi))
  calc
    _ = ∑ j ∈ J, ∑ n ∈ S with Nat.log 2 n = j, g n := (sum_fiberwise_of_maps_to hj _).symm
    _ ≤ ∑ _j ∈ J, B := sum_le_sum fun j _ => hsum j
    _ = _ := by simp [J,nsmul_eq_mul]

theorem natLog_two_le_real_log_div (M : ℕ) : (Nat.log 2 M : ℝ) ≤ Real.log M / Real.log 2 := by
  simpa only [Nat.log2_eq_log_two, Real.logb] using Real.log2_le_logb M

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.product_dyadic_cover
#print axioms LiLiuRemoteSelberg.natLog_two_le_real_log_div

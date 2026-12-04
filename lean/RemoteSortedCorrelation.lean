import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace LiLiuRemoteSelberg

theorem sorted_correlation_le {ι : Type*} (S : Finset ι) (o : ι → ℕ) (w : ι → ι → ℝ)
    (det : ι → ι → ℤ) (T : ℕ) (P : ι → ι → Prop) [DecidableRel P]
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hP : ∀ i j, P i j → P j i)
    (hdet : ∀ i ∈ S, ∀ j ∈ S, P i j → det i j ∈ Icc (-(T:ℤ)) T) :
    (∑ i ∈ S, ∑ j ∈ S, if P i j then w i j else 0) ≤
      2 * ∑ b ∈ Icc (-(T:ℤ)) T, ∑ i ∈ S, ∑ j ∈ S,
        if o i ≤ o j ∧ det i j = b ∧ P i j then w i j else 0 := by
  classical
  let U (i j : ι) := if o i ≤ o j ∧ P i j then w i j else 0
  let B := Icc (-(T:ℤ)) T
  let F (b : ℤ) (i j : ι) := if o i ≤ o j ∧ det i j = b ∧ P i j then w i j else 0
  have hU (i j : ι) : 0 ≤ U i j := by unfold U; split <;> first | exact hw i j | exact le_rfl
  have hpair (i j : ι) : (if P i j then w i j else 0) ≤ U i j + U j i := by
    by_cases h : P i j
    · rw [ite_eq_left h]
      rcases le_total (o i) (o j) with hij | hji
      · rw [show U i j = w i j from ite_eq_left ⟨hij,h⟩]
        exact le_add_of_nonneg_right (hU j i)
      · rw [show U j i = w j i from ite_eq_left ⟨hji,hP i j h⟩, hs i j]
        exact le_add_of_nonneg_left (hU i j)
    · exact (ite_eq_right h).le.trans (add_nonneg (hU i j) (hU j i))
  have hbin (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) : U i j = ∑ b ∈ B, F b i j := by
    by_cases hij : o i ≤ o j <;> by_cases h : P i j
    · simp [U,F,hij,h,hdet i hi j hj h,B]
    all_goals simp [U,F,hij,h]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (U i j + U j i) := sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ = 2 * (∑ i ∈ S, ∑ j ∈ S, U i j) := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun i j => U j i),two_mul]
    _ = 2 * (∑ i ∈ S, ∑ j ∈ S, ∑ b ∈ B, F b i j) := by
      exact congrArg (2 * ·) (sum_congr rfl fun i hi => sum_congr rfl fun j hj => hbin i hi j hj)
    _ = _ := by
      apply congrArg (2 * ·)
      change _ = ∑ b ∈ B, ∑ i ∈ S, ∑ j ∈ S, F b i j
      rw [sum_comm (s := B) (t := S)]
      exact sum_congr rfl fun i _ => sum_comm

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sorted_correlation_le

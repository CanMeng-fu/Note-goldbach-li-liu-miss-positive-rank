import RemotePrimeRatioMass

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

/-- The reciprocal weight of a distinct ordered pair of positive integers
with equal or opposite residues. -/
def orderedReciprocal (N n m : ℕ) : ℝ :=
  if 0 < n ∧ 0 < m ∧ n ≠ m ∧
      ((n : ZMod N) = m ∨ (n : ZMod N) = -(m : ZMod N)) then
    1 / ((n : ℝ) * m)
  else 0

theorem orderedReciprocal_nonneg (N n m : ℕ) : 0 ≤ orderedReciprocal N n m := by
  unfold orderedReciprocal
  split <;> positivity

theorem ordered_reciprocal_mass_le {N M : ℕ} [NeZero N] (he : Even N)
    (hN : 4 ≤ N) (hM : N ≤ M) :
    (∑ n ∈ range (M+1), ∑ m ∈ range (M+1), orderedReciprocal N n m) ≤
      12*(1+Real.log M)^2/(N : ℝ) := by
  classical
  let A := Icc 1 M
  have hA : range (M+1) = insert 0 A := by
    ext n
    simp only [A,mem_range,mem_insert,mem_Icc]
    omega
  have hz : 0 ∉ A := by simp [A]
  have hleft (m : ℕ) : orderedReciprocal N 0 m = 0 := by simp [orderedReciprocal]
  have hright (n : ℕ) : orderedReciprocal N n 0 = 0 := by simp [orderedReciprocal]
  let R (m n : ℕ) := (m : ZMod N) = n ∨ (m : ZMod N) = -(n : ZMod N)
  have hsymm (m n : ℕ) : R m n ↔ R n m := by
    dsimp [R]
    constructor <;> rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,neg_neg])
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,neg_neg])
  let U (n m : ℕ) : ℝ := if n < m ∧ R m n then 1 / ((n : ℝ) * m) else 0
  have hpair (n m : ℕ) (hn : n ∈ A) (hm : m ∈ A) :
      orderedReciprocal N n m = U n m + U m n := by
    have hn' : 0 < n := (mem_Icc.mp hn).1
    have hm' : 0 < m := (mem_Icc.mp hm).1
    change (if 0 < n ∧ 0 < m ∧ n ≠ m ∧ R n m then _ else 0) = _
    rcases lt_trichotomy n m with h | h | h
    · simp [U,hn',hm',h,h.ne,not_lt.mpr h.le,hsymm n m]
    · subst m
      simp [U]
    · simp [U,hn',hm',h,h.ne',not_lt.mpr h.le,mul_comm]
  have hupper : (∑ n ∈ A, ∑ m ∈ A, U n m) ≤ 6*(1+Real.log M)^2/(N : ℝ) := by
    simpa only [U,A,R,Finset.sum_filter] using prime_ratio_mass_le he hN hM
  calc
    _ = ∑ n ∈ A, ∑ m ∈ A, orderedReciprocal N n m := by
      simp only [hA,sum_insert hz,hleft,hright,sum_const_zero,zero_add]
    _ = (∑ n ∈ A, ∑ m ∈ A, U n m) + (∑ m ∈ A, ∑ n ∈ A, U n m) := by
      simp_rw [← sum_add_distrib]
      exact sum_congr rfl fun n hn => sum_congr rfl fun m hm => hpair n m hn hm
    _ = 2 * ∑ n ∈ A, ∑ m ∈ A, U n m := by
      rw [sum_comm (f := fun m n => U n m), two_mul]
    _ ≤ 2 * (6*(1+Real.log M)^2/(N : ℝ)) := by gcongr
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.orderedReciprocal_nonneg
#print axioms LiLiuRemoteSelberg.ordered_reciprocal_mass_le

import RemoteNullModel
import RemoteNullArithmetic

namespace LiLiuRemoteNull

open ConditionalGoldbach GoldbachSpectral435 GoldbachSpectral435.FiniteDiscrepancy
open Finset

private theorem exists_grid_shift {z d N : ℕ} (hp : 0 < z) (hb : z < 2*d*N) (hv : N ∣ z) :
    ∃ j ∈ range (2*d), z = (j+1)*N := by
  obtain ⟨j, rfl⟩ := hv
  cases j with
  | zero => simp at hp
  | succ j =>
    rw [Nat.mul_comm] at hb
    have bound := Nat.lt_of_mul_lt_mul_right hb
    exact ⟨j, mem_range.mpr (by omega), Nat.mul_comm _ _⟩

/-- Shift avoidance of the physical support kills the discrete arithmetic
form as well as the continuous model. -/
theorem arithmetic_zero_of_avoids {U : Set ℝ} {N d : ℕ} [NeZero N] (hd : 0 < d)
    (hu : AvoidsShifts U d) (f : ℝ → ℝ) (wf : FiniteModelWeight f)
    (hf : Function.support f ⊆ U) : arithmetic N (d*N) f = 0 := by
  have quotient (z j : ℕ) (e : z = (j+1)*N) :
      (z : ℝ)/(d*N : ℕ) = ((j+1 : ℕ) : ℝ)/d := by
    rw [e]
    push_cast
    have nn := (Nat.cast_pos.mpr (NeZero.pos N) : 0 < (N : ℝ)).ne'
    field_simp [nn, (Nat.cast_pos.mpr hd : 0 < (d : ℝ)).ne']
  have diff {a b : ℕ} (hb : b < d*N) (hlt : a < b)
      (haU : (a : ℝ)/(d*N : ℕ) ∈ U) (hbU : (b : ℝ)/(d*N : ℕ) ∈ U) :
      (a : ZMod N) ≠ (b : ZMod N) := by
    intro e
    have dv := ((ZMod.natCast_eq_natCast_iff _ _ _).mp e).dvd'
    have bnd : b-a < 2*d*N := by rw [Nat.mul_assoc, two_mul]; omega
    obtain ⟨j, hj, he⟩ := exists_grid_shift (Nat.sub_pos_of_lt hlt) bnd dv
    apply (hu _ haU _ hbU j hj).1
    rw [← quotient _ _ he, Nat.cast_sub hlt.le, sub_div]
  unfold arithmetic
  apply sum_eq_zero
  intro m hm
  apply sum_eq_zero
  intro n hn
  by_cases hfm : f ((m : ℝ)/(d*N : ℕ)) = 0
  · simp only [sampleValue, hfm, mul_zero, zero_div, Complex.ofReal_zero, zero_mul]
  by_cases hfn : f ((n : ℝ)/(d*N : ℕ)) = 0
  · simp only [sampleValue, hfn, mul_zero, zero_div, Complex.ofReal_zero, zero_mul]
  have hmU := hf hfm
  have hnU := hf hfn
  have mb := mem_range.mp hm
  have nb := mem_range.mp hn
  have mp : 0 < m := by
    by_contra! hz
    exact hfm (by simpa [Nat.eq_zero_of_le_zero hz] using wf.eq_zero_of_nonpos (le_refl (0 : ℝ)))
  have anti : (n : ZMod N) ≠ -(m : ZMod N) := by
    intro e
    have ze : ((n+m : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_add, add_eq_zero_iff_eq_neg]; exact e
    have bnd : n+m < 2*d*N := by rw [Nat.mul_assoc, two_mul]; omega
    obtain ⟨j, hj, he⟩ := exists_grid_shift (by omega : 0 < n+m) bnd
      ((ZMod.natCast_eq_zero_iff _ _).mp ze)
    apply (hu _ hnU _ hmU j hj).2
    rw [← quotient _ _ he, Nat.cast_add, add_div]
  have sign : offDiagonalSign N n m = 0 := by
    rcases lt_trichotomy n m with lt | same | gt
    · simp [offDiagonalSign, residueSign, anti, diff mb lt hnU hmU, lt.ne]
    · subst m
      simp [offDiagonalSign, residueSign, anti, Nat.coprime_mul_iff_left]
    · simp [offDiagonalSign, residueSign, anti, (diff nb gt hmU hnU).symm, gt.ne']
  rw [sign, mul_zero]

#print axioms arithmetic_zero_of_avoids

end LiLiuRemoteNull

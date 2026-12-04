import Mathlib

open Finset
namespace LiLiuBulkMass

/-- If the exceptional set is small enough, one positive step avoids it
at all of its first k multiples. The whole progression stays inside H. -/
theorem exists_step_avoiding {H k : ℕ} (B : Finset ℕ)
    (hsize : k*(k*B.card+1) ≤ H) :
    ∃ d : ℕ, 0<d ∧ k*d≤H ∧ ∀ j : ℕ, 0<j → j≤k → j*d∉B := by
  classical
  let D := k*B.card+1
  let S := Icc 1 D
  let bad (j : ℕ) := S.filter (fun d => j*d∈B)
  let U := (Icc 1 k).biUnion bad
  have cap (j : ℕ) (hj : j∈Icc 1 k) : (bad j).card≤B.card := by
    apply card_le_card_of_injOn (fun d => j*d)
    · intro d hd; exact (mem_filter.mp hd).2
    · intro d _ e _ he; exact Nat.eq_of_mul_eq_mul_left (mem_Icc.mp hj).1 he
  have hU : U.card ≤ k*B.card := calc
    _ ≤ ∑ j∈Icc 1 k,(bad j).card := card_biUnion_le
    _ ≤ ∑ _∈Icc 1 k,B.card := sum_le_sum cap
    _ = _ := by simp
  have hs : U.card < S.card := by simpa [S,D] using Nat.lt_succ_of_le hU
  obtain ⟨d,hd,hgood⟩ := exists_mem_notMem_of_card_lt_card hs
  obtain ⟨dpos,dup⟩ := mem_Icc.mp hd
  refine ⟨d,dpos,(Nat.mul_le_mul_left k dup).trans hsize,?_⟩
  intro j jpos jle h
  exact hgood (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨jpos,jle⟩,mem_filter.mpr ⟨hd,h⟩⟩)

/-- The step may be constrained to multiples of a prescribed positive modulus.
Selecting its multiplier uses the same number of discarded candidates. -/
theorem exists_multiple_avoiding {H k Q : ℕ} (B : Finset ℕ) (hQ : 0<Q)
    (hsize : Q*(k*(k*B.card+1))≤H) :
    ∃ d : ℕ, 0<d ∧ Q∣d ∧ k*d≤H ∧ ∀ j : ℕ, 0<j → j≤k → j*d∉B := by
  classical
  let D := k*(k*B.card+1)
  let C := (Icc 1 D).filter fun n => Q*n∈B
  have c : C.card≤B.card := by
    apply card_le_card_of_injOn (fun n => Q*n)
    · intro n hn; exact (mem_filter.mp hn).2
    · intro a _ b _ e; exact Nat.eq_of_mul_eq_mul_left hQ e
  have size : k*(k*C.card+1)≤D := Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left k c) 1)
  obtain ⟨v,hv,hd,havoid⟩ := exists_step_avoiding C size
  refine ⟨Q*v,Nat.mul_pos hQ hv,⟨v,rfl⟩,?_,?_⟩
  · simpa only [Nat.mul_left_comm] using (Nat.mul_le_mul_left Q hd).trans hsize
  intro j jp jk hb
  apply havoid j jp jk
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos jp hv,(Nat.mul_le_mul_right v jk).trans hd⟩,?_⟩
  simpa only [Nat.mul_left_comm] using hb

end LiLiuBulkMass
#print axioms LiLiuBulkMass.exists_step_avoiding
#print axioms LiLiuBulkMass.exists_multiple_avoiding

import RemoteModelDivisors

noncomputable section
open Finset
namespace LiLiuRemoteModel

/-- On a dyadic interval the reciprocal moment loses just its left endpoint.
No restriction on prime factors of N enters the constant. -/
private theorem dyadic_tail (N X : ℕ) (hX : 0 < X) :
    (∑ q∈Ioc X (2*X),coefficient N q/(q:ℝ)) ≤ 8/(X:ℝ) := by
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr hX
  let w (q : ℕ) := (q:ℝ)*coefficient N q
  have term (q : ℕ) (hq : q∈Ioc X (2*X)) :
      coefficient N q/(q:ℝ)*(X:ℝ)^2 ≤ w q := by
    have hlt : (X:ℝ)<q := by exact_mod_cast (mem_Ioc.mp hq).1
    have hq0 := hx.trans hlt
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hlt.le 2) (coefficient_nonneg N q)
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hq0).mpr
    dsimp only [w]
    nlinarith only [hh]
  have hsub : Ioc X (2*X) ⊆ Icc 1 (2*X) := fun q h =>
    mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1; omega,(mem_Ioc.mp h).2⟩
  have hpart := sum_le_sum_of_subset_of_nonneg (f:=w) hsub
    (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (coefficient_nonneg N q))
  have hup := (sum_le_sum term).trans (hpart.trans (coefficient_prefix N (2*X)))
  rw [←sum_mul] at hup
  apply (le_div_iff₀ hx).mpr
  apply (mul_le_mul_iff_left₀ hx).mp
  push_cast at hup
  nlinarith only [hup]

/-- Uniform tail for the actual Euler coefficients over a finite arbitrary
interval, with no factor growing with the upper cutoff. -/
theorem coefficient_tail (N Y T : ℕ) (hY : 0 < Y) :
    (∑ q∈Ioc Y T,coefficient N q/(q:ℝ)) ≤ 16/(Y:ℝ) := by
  let f (q : ℕ) := coefficient N q/(q:ℝ)
  let X (n : ℕ) := Y*2^n
  have hx (n : ℕ) : 0 < X n := Nat.mul_pos hY (by positivity)
  have step (n : ℕ) : X (n+1)=2*X n := by dsimp only [X]; rw [pow_succ]; ring
  have hYX (n : ℕ) : Y ≤ X n := Nat.le_mul_of_pos_right _ (by positivity)
  have h (n : ℕ) : (∑ q∈Ioc Y (X n),f q) ≤ 16/(Y:ℝ)-16/(X n:ℝ) := by
    induction n with
    | zero => simp [X]
    | succ n ih =>
      rw [step,←sum_Ioc_consecutive f (hYX n) (by omega : X n≤2*X n)]
      have hh := add_le_add ih (dyadic_tail N (X n) (hx n))
      apply hh.trans_eq
      push_cast
      field_simp
      ring
  have hT : T ≤ X T := T.lt_two_pow_self.le.trans
    (by simpa [X,Nat.mul_comm] using Nat.le_mul_of_pos_right (2^T) hY)
  have hsub : Ioc Y T ⊆ Ioc Y (X T) := fun _ h => mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hT⟩
  exact (sum_le_sum_of_subset_of_nonneg (f:=f) hsub
    (fun q _ _ => div_nonneg (coefficient_nonneg N q) (Nat.cast_nonneg _))).trans
    ((h T).trans (sub_le_self _ (by positivity)))

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.coefficient_tail

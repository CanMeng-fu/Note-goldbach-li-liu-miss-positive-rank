import RemoteSquareResidueHarmonic
import Mathlib.Data.ZMod.Basic

open Finset

namespace LiLiuRemoteSelberg

/-- Reciprocal product mass of distinct pairs with equal or opposite residues,
counting each pair once even when the two congruence classes coincide. -/
theorem prime_ratio_mass_le {N M : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N) (hM : N ≤ M) :
    (∑ n ∈ Icc 1 M, ∑ m ∈ (Icc 1 M).filter (fun m : ℕ =>
      n < m ∧ ((m : ZMod N)=n ∨ (m : ZMod N)=-(n : ZMod N))), 1/((n:ℝ)*(m:ℝ))) ≤
      6*(1+Real.log M)^2/(N:ℝ) := by
  classical
  let Y := N/2
  let L := 1+Real.log M
  let A := Icc 1 M
  let T (n : ℕ) := A.filter (fun m : ℕ =>
    n < m ∧ ((m : ZMod N)=n ∨ (m : ZMod N)=-(n : ZMod N)))
  let F (t : ZMod N) := (Icc Y M).filter (fun m : ℕ => (m:ZMod N)=t)
  have hY : 1 ≤ Y := by dsimp [Y]; omega
  have hYM : Y ≤ M := (Nat.div_le_self N 2).trans hM
  have hNR : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hYR : 0 < (Y:ℝ) := by exact_mod_cast hY
  have htw : (2:ℝ)*Y=N := by
    exact_mod_cast (Nat.mul_div_cancel' he.two_dvd)
  have hone : 1/(Y:ℝ)=2/(N:ℝ) := (div_eq_div_iff hYR.ne' hNR.ne').mpr (by linarith)
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg M]
  have hF (t : ZMod N) : ∑ m ∈ F t, 1/(m:ℝ) ≤ (2+L)/(N:ℝ) := by
    calc
      _ ≤ ∑ m ∈ (Icc Y M).filter (fun m => m%N=t.val%N), 1/(m:ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨hi,heq⟩ := mem_filter.mp hm
          exact mem_filter.mpr ⟨hi,(ZMod.natCast_eq_natCast_iff' _ _ _).mp
            (heq.trans t.natCast_zmod_val.symm)⟩
        · intros; positivity
      _ ≤ _ := by
        simpa only [hone,add_div,L] using residue_harmonic_le (NeZero.pos N) hY hYM t.val
  have hrow (n : ℕ) : ∑ m ∈ T n, 1/(m:ℝ) ≤ 6*L/(N:ℝ) := by
    have hsub : T n ⊆ F n ∪ F (-(n:ZMod N)) := by
      intro m hm
      obtain ⟨hmi,hnm,hclass⟩ := mem_filter.mp hm
      have hmM := (mem_Icc.mp hmi).2
      rcases hclass with hs | hs
      · have hd := ((ZMod.natCast_eq_natCast_iff n m N).mp hs.symm).dvd'
        have hdist := Nat.le_of_dvd (by omega : 0<m-n) hd
        exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [Y]; omega,hmM⟩,hs⟩)
      · have hz : ((m+n:ℕ):ZMod N)=0 := by rw [Nat.cast_add, hs, neg_add_cancel]
        have hd := Nat.le_of_dvd (by omega : 0<m+n) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [Y]; omega,hmM⟩,hs⟩)
    calc
      _ ≤ ∑ m ∈ F n ∪ F (-(n:ZMod N)), 1/(m:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (∑ m ∈ F n, 1/(m:ℝ))+(∑ m ∈ F (-(n:ZMod N)), 1/(m:ℝ)) := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg (fun m _ => by positivity))
      _ ≤ (2+L)/(N:ℝ) + (2+L)/(N:ℝ) := add_le_add (hF _) (hF _)
      _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNR.le
  have htotal : ∑ n ∈ A, 1/(n:ℝ) ≤ L := by
    simpa only [A,L,one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log M
  calc
    _ = ∑ n ∈ A, (1/(n:ℝ))*(∑ m ∈ T n, 1/(m:ℝ)) := by
      apply sum_congr rfl
      intro n _
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      ring
    _ ≤ ∑ n ∈ A, (1/(n:ℝ))*(6*L/(N:ℝ)) :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hrow n) (by positivity)
    _ ≤ L*(6*L/(N:ℝ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right htotal (by positivity)
    _ = _ := by dsimp [L]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prime_ratio_mass_le

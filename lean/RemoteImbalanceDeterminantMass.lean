import RemoteSortedCorrelation
import RemoteDeterminantRow
import RemoteImbalanceRatio

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

def slopeDet (i j : ℕ×ℕ) : ℤ := (i.2:ℤ)*j.1-(j.2:ℤ)*i.1

def smallSlopePair (N T : ℕ) (i j : ℕ×ℕ) : Prop :=
  abs (imbalanceFreq N i-imbalanceFreq N j)<Real.log 2 ∧ abs (slopeDet i j)≤(T:ℤ)

noncomputable instance (N T : ℕ) : DecidableRel (smallSlopePair N T) := Classical.decRel _

private theorem harmonic_mass (n : ℕ) :
    ∑ p∈Icc 1 n, 1/(p:ℝ) ≤ 1+Real.log n := by
  simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log n

theorem small_slope_pair_mass {N A J T : ℕ} (b : ℕ×ℕ → ℂ) {C : ℝ} (hC : 0≤C)
    (hc : ∀ i∈shortShiftPrimes N A ×ˢ Icc 1 J, b i≠0 → i.2.Coprime i.1)
    (hpair : ∀ i∈shortShiftPrimes N A ×ˢ Icc 1 J, ∀ j∈shortShiftPrimes N A ×ˢ Icc 1 J,
      smallSlopePair N T i j → ‖b i‖*‖b j‖ ≤ (C/(i.2:ℝ))*(1/(j.1:ℝ))) :
    let S := shortShiftPrimes N A ×ˢ Icc 1 J
    (∑ i∈S, ∑ j∈S, if smallSlopePair N T i j then ‖b i‖*‖b j‖ else 0) ≤
      2*(2*(T:ℝ)+1)*C*(1+Real.log A)^2*(1+Real.log J) := by
  classical
  intro S
  let P := smallSlopePair N T
  let w (i j : ℕ×ℕ) := ‖b i‖*‖b j‖
  have hsym (i j : ℕ×ℕ) : P i j → P j i := by
    have he : slopeDet j i = -slopeDet i j := by dsimp only [slopeDet]; ring
    intro h
    change abs (imbalanceFreq N j-imbalanceFreq N i)<Real.log 2 ∧ abs (slopeDet j i)≤(T:ℤ)
    rwa [he,abs_neg,abs_sub_comm]
  have hdet (i : ℕ×ℕ) (_hi : i∈S) (j : ℕ×ℕ) (_hj : j∈S) (h : P i j) :
      slopeDet i j∈Icc (-(T:ℤ)) T := mem_Icc.mpr (abs_le.mp h.2)
  have hsort := sorted_correlation_le S Prod.fst w slopeDet T P (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun i j => mul_comm ..) hsym hdet
  let H (a : ℕ) := 1+Real.log a
  have hH (a : ℕ) : 0≤H a := by dsimp [H]; linarith only [Real.log_natCast_nonneg a]
  let row (l : ℤ) (i : ℕ×ℕ) := ∑ j∈S,
    if i.1≤j.1 ∧ slopeDet i j=l ∧ P i j then w i j else 0
  have hr (l : ℤ) (i : ℕ×ℕ) (hi : i∈S) :
      row l i ≤ (C/(i.2:ℝ))*(H A/(i.1:ℝ)) := by
    have hnon : 0≤C/(i.2:ℝ) := div_nonneg hC (Nat.cast_nonneg _)
    by_cases hb : b i=0
    · simpa [row,w,hb] using mul_nonneg hnon (div_nonneg (hH A) (Nat.cast_nonneg _))
    have hip := (mem_Icc.mp (mem_filter.mp (mem_product.mp hi).1).1).1
    let R := determinantRow i.1 i.2 A J l
    let U := S.filter (fun j : ℕ×ℕ => i.1≤j.1 ∧ slopeDet i j=l ∧ P i j)
    have hsub : U⊆R := by
      intro j hj
      obtain ⟨hj,ho,he,_⟩ := mem_filter.mp hj
      obtain ⟨hp,hk⟩ := mem_product.mp hj
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ho,(mem_Icc.mp (mem_filter.mp hp).1).2⟩,hk⟩,he⟩
    have hrow : row l i = ∑ j∈U, w i j := (sum_filter ..).symm
    rw [hrow]
    calc
      _ ≤ ∑ j∈U, (C/(i.2:ℝ))*(1/(j.1:ℝ)) := sum_le_sum (fun j hj =>
        hpair i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2.2.2)
      _ ≤ ∑ j∈R, (C/(i.2:ℝ))*(1/(j.1:ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => mul_nonneg hnon (by positivity))
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (determinant_row_mass_le hip (hc i hi hb) A J l) hnon
  have hprime : (∑ p∈shortShiftPrimes N A, 1/(p:ℝ)) ≤ H A :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by positivity)).trans (harmonic_mass A)
  have hrows (l : ℤ) : ∑ i∈S, row l i ≤ C*(H A)^2*(H J) := calc
    _ ≤ ∑ i∈S, (C/(i.2:ℝ))*(H A/(i.1:ℝ)) := sum_le_sum (hr l)
    _ = (C*H A)*((∑ p∈shortShiftPrimes N A, 1/(p:ℝ))*(∑ j∈Icc 1 J, 1/(j:ℝ))) := by
      simp only [S,sum_product,mul_sum,sum_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
      ring
    _ ≤ (C*H A)*(H A*H J) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (hH A))
      exact mul_le_mul hprime (harmonic_mass J) (sum_nonneg (fun _ _ => by positivity)) (hH A)
    _ = _ := by ring
  apply hsort.trans
  change 2*(∑ l∈Icc (-(T:ℤ)) T, ∑ i∈S, row l i) ≤ _
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun l _ => hrows l)) (by norm_num : 0≤(2:ℝ))).trans
  have hcard : ((Icc (-(T:ℤ)) T).card:ℝ)=2*(T:ℝ)+1 := by
    rw [Int.card_Icc]
    have he : (T:ℤ)+1-(-(T:ℤ))=(↑(2*T+1):ℤ) := by push_cast; ring
    rw [he,Int.toNat_natCast]
    push_cast
    rfl
  rw [sum_const,nsmul_eq_mul,hcard]
  dsimp only [H]
  ring_nf
  exact le_rfl

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.small_slope_pair_mass

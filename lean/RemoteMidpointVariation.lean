import RemoteReflectedPrimeError
import RemoteShiftVariationScale

noncomputable section
open Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- On the actual part of the grid the logarithmic increments telescope,
so the total variation of a whole smooth midpoint row costs no power of N. -/
theorem midpoint_row_variation {N J r : ℕ} {X σ T B : ℝ} (hn : 0<N) (hX : 1<X) (hlogX : 1≤Real.log X)
    (hσ : 0≤σ) (hσ1 : σ≤1) (hT : 0≤T) (hB : 1≤B) (t : Fin r→ℝ) (ht : ∀ j, |t j|≤T)
    (z : EuclideanSpace ℂ (Fin r)) (hlogs : ∀ j∈Icc 1 (J+1),Real.log (j*N:ℕ)≤B) :
    let F (j : ℕ) := smoothPrimeRow X σ t z (j*N)
    (∀ j∈Icc 1 (J+1),‖F j‖≤(r:ℝ)*‖z‖*B/Real.sqrt N) ∧
    (∑ j∈Icc 1 J,‖F (j+1)-F j‖) ≤ 16*(1+T)*B^2*(r:ℝ)*‖z‖/Real.sqrt N := by
  intro F
  let l (j : ℕ) := Real.log (j*N:ℕ)
  let C := 16*(1+T)*B*(r:ℝ)*‖z‖/Real.sqrt N
  have hnr : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  have hC : 0≤C := by dsimp [C]; positivity
  have hNj {j : ℕ} (hj : 1≤j) : N≤j*N := le_mul_of_one_le_left (Nat.zero_le _) hj
  have hm {j : ℕ} (hj : 1≤j) : l j≤l (j+1) := Real.log_le_log
    (Nat.cast_pos.mpr (hn.trans_le (hNj hj))) (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  constructor
  · intro j hj
    apply (smoothPrimeRow_norm_le hX hσ t z (hlogs j hj)).trans
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hnr)
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hNj (mem_Icc.mp hj).1)))
  have step (j : ℕ) (hj : j∈Icc 1 J) : ‖F (j+1)-F j‖≤C*(l (j+1)-l j) := by
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    have h₁ := hn.trans_le (hNj hj1)
    have h₂ := hn.trans_le (hNj (by omega : 1≤j+1))
    have ha := hlogs j (mem_Icc.mpr ⟨hj1,by omega⟩)
    have hb := hlogs (j+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have hx := smoothPrimeRow_log_lipschitz hX hσ hσ1 hT hB t ht z h₁ h₂
      (show j*N≤2*((j+1)*N) from (Nat.mul_le_mul_right N (Nat.le_succ j)).trans
        (le_mul_of_one_le_left (Nat.zero_le _) (by decide : 1≤2)))
      ha hb (perron_weight_log_lipschitz hX hlogX h₁ h₂)
    change ‖F (j+1)-F j‖≤16*(1+T)*B*r*‖z‖*|l (j+1)-l j|/Real.sqrt (j*N:ℕ) at hx
    rw [abs_of_nonneg (sub_nonneg.mpr (hm hj1))] at hx
    apply hx.trans
    calc
      _ ≤ 16*(1+T)*B*r*‖z‖*(l (j+1)-l j)/Real.sqrt N := by
        exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr (hm hj1)))
          (Real.sqrt_pos.mpr hnr) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hNj hj1)))
      _ = _ := by dsimp only [C]; ring
  have tel (n : ℕ) : (∑ j∈Icc 1 n,(l (j+1)-l j))=l (n+1)-l 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega),ih]; ring
  apply (sum_le_sum step).trans
  rw [←mul_sum,tel]
  have htop := hlogs (J+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have hb : l (J+1)-l 1≤B := sub_le_self _ (Real.log_natCast_nonneg _) |>.trans htop
  exact (mul_le_mul_of_nonneg_left hb hC).trans_eq (by dsimp [C]; ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.midpoint_row_variation

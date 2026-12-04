import RemoteHeightMean
import RemoteHeightGapRow

noncomputable section
open Finset MeasureTheory Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- For separated frequencies the off-diagonal mean-square error grows
only logarithmically with the number of frequencies. -/
theorem separated_height_mean_square_le {ι : Type*} (S : Finset ι) (a : ι→ℂ) (w : ι→ℝ)
    {Δ T : ℝ} (hΔ : 0<Δ) (hT : 0≤T)
    (hgap : ∀ i∈S, ∀ j∈S, i≠j → Δ ≤ |w i-w j|) :
    (∫ t in (0:ℝ)..T, ‖∑ i ∈ S, a i*heightPhase (w i) t‖^2) ≤
      (T+4*(1+Real.log S.card)/Δ)*(∑ i ∈ S, ‖a i‖^2) := by
  classical
  let b (i j : ι) := ∫ t in (0:ℝ)..T, (a i*conj (a j))*heightPhase (w i-w j) t
  let K (i j : ι) := 1/|w i-w j|
  let H := 2*(1+Real.log S.card)/Δ
  have hk (i j : ι) : K i j = K j i := by dsimp [K]; rw [abs_sub_comm]
  have hr (i : ι) (hi : i∈S) : ∑ j ∈ S, K i j ≤ H := height_gap_full_row_le S w hΔ hgap hi
  have bound (i : ι) (hi : i∈S) (j : ι) (hj : j∈S) : ‖b i j‖ ≤
      (if j=i then T*‖a i‖^2 else 0) + (‖a i‖^2*K i j + ‖a j‖^2*K i j) := by
    by_cases he : j=i
    · subst j
      simp [b,K,heightPhase,Complex.mul_conj',abs_of_nonneg hT,mul_comm]
    · have hw : 0 < |w i-w j| := hΔ.trans_le (hgap i hi j hj (Ne.symm he))
      have hphase := height_phase_integral (abs_pos.mp hw) T
      dsimp only [b]
      rw [intervalIntegral.integral_const_mul,norm_mul,norm_mul,Complex.norm_conj,
        ite_eq_right he,zero_add]
      calc
        _ ≤ (‖a i‖*‖a j‖)*(2/|w i-w j|) :=
          mul_le_mul_of_nonneg_left hphase (by positivity)
        _ = (2*‖a i‖*‖a j‖)*K i j := by dsimp [K]; ring
        _ ≤ (‖a i‖^2+‖a j‖^2)*K i j := mul_le_mul_of_nonneg_right
          (by nlinarith only [sq_nonneg (‖a i‖-‖a j‖)]) (by dsimp [K]; positivity)
        _ = _ := add_mul ..
  have rows : (∑ i ∈ S, ∑ j ∈ S, ‖a i‖^2*K i j) ≤ H*(∑ i ∈ S, ‖a i‖^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [←mul_sum,mul_comm H]
    exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
  have cols : (∑ i ∈ S, ∑ j ∈ S, ‖a j‖^2*K i j) ≤ H*(∑ i ∈ S, ‖a i‖^2) := by
    rw [sum_comm]
    simpa only [hk] using rows
  have diag : (∑ i ∈ S, ∑ j ∈ S, if j=i then T*‖a i‖^2 else 0) =
      T*(∑ i ∈ S, ‖a i‖^2) := by
    simp only [sum_ite_eq',mul_sum]
    exact sum_congr rfl fun i hi => ite_eq_left hi
  let I := ∫ t in (0:ℝ)..T, ‖∑ i ∈ S, a i*heightPhase (w i) t‖^2
  have hint : (I:ℂ) = ∑ i ∈ S, ∑ j ∈ S, b i j := height_mean_square_expansion S a w T
  calc
    I ≤ ‖(I:ℂ)‖ := by simpa only [Complex.norm_real,Real.norm_eq_abs] using le_abs_self I
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((if j=i then T*‖a i‖^2 else 0) +
         (‖a i‖^2*K i j + ‖a j‖^2*K i j)) := by
      rw [hint]
      exact (norm_sum_le ..).trans (sum_le_sum fun i hi => (norm_sum_le ..).trans (sum_le_sum (bound i hi)))
    _ ≤ T*(∑ i ∈ S, ‖a i‖^2) + (H*(∑ i ∈ S, ‖a i‖^2)+H*(∑ i ∈ S, ‖a i‖^2)) := by
      simp only [sum_add_distrib,diag]
      exact add_le_add le_rfl (add_le_add rows cols)
    _ = _ := by dsimp [H]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.separated_height_mean_square_le

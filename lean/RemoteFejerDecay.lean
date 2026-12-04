import RemoteFejerPrimeGrid

open Finset

namespace LiLiuRemoteSelberg

private theorem phase_grid_pow (c L w : ℝ) (n : ℕ) :
    heightPhase w (gridHeight c L n) = heightPhase w (gridHeight c L 1)^n := by
  unfold heightPhase gridHeight
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_norm (w t : ℝ) : ‖heightPhase w t‖ = 1 := by
  simp [heightPhase, Complex.norm_exp]

private theorem weight_eq_geom (m : ℕ) (c L w : ℝ) : gridFrequencyWeight m c L w =
    ‖∑ n ∈ range m, heightPhase w (gridHeight c L 1)^n‖^2 := by
  have he := sum_congr (s₁ := univ) rfl (fun (i : Fin m) _ => phase_grid_pow c L w i)
  unfold gridFrequencyWeight
  rw [he, Fin.sum_univ_eq_sum_range]

theorem gridFrequencyWeight_le_sq (m : ℕ) (c L w : ℝ) :
    gridFrequencyWeight m c L w ≤ (m : ℝ)^2 := by
  unfold gridFrequencyWeight
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le ..).trans_eq (by simp only [phase_norm, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one])

theorem gridFrequencyWeight_eq_sq (m : ℕ) {c L w : ℝ}
    (hz : heightPhase w (gridHeight c L 1) = 1) :
    gridFrequencyWeight m c L w = (m : ℝ)^2 := by
  simp [weight_eq_geom, hz]

theorem gridFrequencyWeight_le_inv_sq (m : ℕ) {c L w : ℝ}
    (hz : heightPhase w (gridHeight c L 1) ≠ 1) :
    gridFrequencyWeight m c L w ≤ 4 / ‖1-heightPhase w (gridHeight c L 1)‖^2 := by
  let z := heightPhase w (gridHeight c L 1)
  have hzn : ‖z‖ = 1 := phase_norm ..
  have hpos : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have hgeom := congrArg norm (geom_sum_mul_neg z m)
  rw [norm_mul] at hgeom
  have hbound : ‖∑ n ∈ range m, z^n‖ * ‖1-z‖ ≤ 2 := by
    rw [hgeom]
    exact (norm_sub_le (1 : ℂ) (z^m)).trans_eq (by norm_num [norm_pow, hzn])
  have hrange : gridFrequencyWeight m c L w = ‖∑ n ∈ range m, z^n‖^2 := weight_eq_geom m c L w
  rw [hrange]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hpos.le) hbound 2).trans_eq (by norm_num)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.gridFrequencyWeight_le_sq
#print axioms LiLiuRemoteSelberg.gridFrequencyWeight_eq_sq
#print axioms LiLiuRemoteSelberg.gridFrequencyWeight_le_inv_sq

import HalfScaleBudget

namespace LiLiuPositiveRank

/-- Distinct additive costs and quadratic scales still leave a strict
half-scale margin whenever the leading coefficients satisfy `C*L < 4*Z`. -/
theorem eventually_scaled_half_energy_lt {E A L Z C : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hL : 0 < L) (hZ : 0 < Z) (hC : 0 < C)
    (hgap : C*L < 4*Z) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ᶠ k : ℕ in Filter.atTop, s ≤ k ∧
      C*(E + L*((((k+s+1)/2 : ℕ) : ℝ))^2) <
        (1 - 1/(s:ℝ))*(A + Z*(k:ℝ)^2) := by
  obtain ⟨c,hlo,hhi⟩ := exists_between ((div_lt_iff₀ hZ).mpr hgap)
  have hc : 0 < c := (div_pos (mul_pos hC hL) hZ).trans hlo
  have cost : 0 < c*Z-C*L := sub_pos.mpr ((div_lt_iff₀ hZ).mp hlo)
  obtain ⟨s,hs,hevent⟩ := eventually_half_energy_lt hc hA hZ hhi
  obtain ⟨M,hM⟩ := exists_nat_gt (C*E/(c*Z-C*L))
  refine ⟨s, hs, ?_⟩
  filter_upwards [hevent,Filter.eventually_ge_atTop (2*M)] with k hk hm
  refine ⟨hk.1, lt_of_le_of_lt ?_ hk.2⟩
  let t := (k+s+1)/2
  have mt : M ≤ t := by dsimp [t]; omega
  have tp : (0 : ℝ) < M := (div_pos (mul_pos hC hE) cost).trans hM
  have t1 : 1 ≤ (t : ℝ) := by
    have mp : 0 < M := by exact_mod_cast tp
    exact_mod_cast mp.trans_le mt
  have et : C*E < (t : ℝ)*(c*Z-C*L) :=
    (div_lt_iff₀ cost).mp (hM.trans_le (Nat.cast_le.mpr mt))
  have sq : (t : ℝ) ≤ (t : ℝ)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sub_nonneg.mpr t1)]
  have es := et.trans_le (mul_le_mul_of_nonneg_right sq cost.le)
  change C * (E + L*(t : ℝ)^2) ≤ c * (A + Z*(t : ℝ)^2)
  nlinarith only [es, mul_pos hc hA]

#print axioms eventually_scaled_half_energy_lt

end LiLiuPositiveRank

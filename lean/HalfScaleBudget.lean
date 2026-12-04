import Mathlib

namespace LiLiuPositiveRank

/-- A half-scale quadratic energy still has a strict asymptotic margin
after any fixed factor below four and a suitable fixed integer offset. -/
theorem eventually_half_energy_lt {C a b : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hb : 0 < b) (h4 : C < 4) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ᶠ k : ℕ in Filter.atTop, s ≤ k ∧
      C * (a + b * (((k+s+1)/2 : ℕ) : ℝ)^2) <
        (1 - 1/(s:ℝ)) * (a + b * (k:ℝ)^2) := by
  obtain ⟨s, hs⟩ := exists_nat_gt (max 1 (1/(1-C/4)))
  have hs1 : (1 : ℝ) < s := (le_max_left _ _).trans_lt hs
  have hs2 : 2 ≤ s := by exact_mod_cast hs1
  have hspos : 0 < (s : ℝ) := by linarith
  have hmul := (div_lt_iff₀ (by linarith : 0 < 1-C/4)).mp ((le_max_right _ _).trans_lt hs)
  have hinv : 1/(s : ℝ) < 1-C/4 := (div_lt_iff₀ hspos).mpr (by linarith [mul_comm (s:ℝ) (1-C/4)])
  let q := 1 - 1/(s : ℝ)
  have hq : C/4 < q := by dsimp [q]; linarith
  have hq0 : 0 < q := (by positivity : 0 < C/4).trans hq
  let D := (q-C/4)*b
  let L := C*b*((s:ℝ)+1)/2
  let H := C*a + C*b*((s:ℝ)+1)^2/4
  have hD : 0 < D := mul_pos (sub_pos.mpr hq) hb
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt ((L+H)/D)
  refine ⟨s, hs2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop s, Filter.eventually_ge_atTop K] with k hsk hKk
  refine ⟨hsk, ?_⟩
  have hk1 : (1 : ℝ) ≤ k := hs1.le.trans (Nat.cast_le.mpr hsk)
  have hkpos : 0 < (k : ℝ) := by linarith
  have hlarge := (div_lt_iff₀ hD).mp (hK.trans_le (Nat.cast_le.mpr hKk))
  have hgap := mul_lt_mul_of_pos_right hlarge hkpos
  have hconst := mul_le_mul_of_nonneg_left hk1 hH
  have hf : (((k+s+1)/2 : ℕ) : ℝ) ≤ ((k:ℝ) + s + 1)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast Nat.div_mul_le_self (k+s+1) 2
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg ((k+s+1)/2) : (0:ℝ) ≤ _) hf 2
  change C * _ < q * _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hsq hb.le) a) hC.le)
  dsimp only [D, L, H] at hgap hconst
  nlinarith only [hgap, hconst, mul_pos hq0 ha]

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.eventually_half_energy_lt

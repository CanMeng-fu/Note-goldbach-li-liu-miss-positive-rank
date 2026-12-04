import Mathlib

namespace LiLiuRankScale

/-- For a quadratic energy budget, one can test a fixed proportion of the
square root of the original rank at the square-root energy threshold. -/
theorem exists_large_scale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ c * Real.sqrt (k : ℝ) ≤ (r : ℝ) ∧
        a + b * (r : ℝ) ^ 2 ≤ Real.sqrt (a + b * (k : ℝ) ^ 2) := by
  let d := min 1 (Real.sqrt b / (2 * b))
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd_one : d ≤ 1 := min_le_left _ _
  have hbd : b * d ≤ Real.sqrt b / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * b)).1
      (min_le_right 1 (Real.sqrt b / (2 * b)))
    dsimp [d]
    linarith
  have hbd_sq : b * d ^ 2 ≤ Real.sqrt b / 2 := calc
    b * d ^ 2 = (b * d) * d := by ring
    _ ≤ b * d := mul_le_of_le_one_right (mul_nonneg hb.le hd.le) hd_one
    _ ≤ _ := hbd
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (max ((2 / d) ^ 2) (2 * a / Real.sqrt b)))
  refine ⟨d / 2, by positivity, K, ?_⟩
  intro k hk
  have hlarge := hK.le.trans (Nat.cast_le.mpr hk)
  have hk_one : (1 : ℝ) ≤ k := (le_max_left _ _).trans hlarge
  have hpair := (le_max_right _ _).trans hlarge
  have hroot : 2 / d ≤ Real.sqrt (k : ℝ) :=
    Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hpair)
  have htwo : 2 ≤ d * Real.sqrt (k : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hd).1 hroot
  have ha_small : a ≤ Real.sqrt b / 2 * k := by
    have h := (div_le_iff₀ hs).1 ((le_max_right _ _).trans hpair)
    linarith
  let r : ℕ := ⌊d * Real.sqrt (k : ℝ)⌋₊
  have hfloor := Nat.lt_floor_add_one (d * Real.sqrt (k : ℝ))
  change d * Real.sqrt (k : ℝ) < (r : ℝ) + 1 at hfloor
  have hr_one : (1 : ℝ) ≤ r := by linarith
  have hr_up : (r : ℝ) ≤ d * Real.sqrt (k : ℝ) := Nat.floor_le (by positivity)
  have hroot_le : Real.sqrt (k : ℝ) ≤ k := (Real.sqrt_le_left (by positivity)).2
    (by nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sub_nonneg.2 hk_one)])
  have hrk : (r : ℝ) ≤ k :=
    (hr_up.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hd_one)).trans hroot_le
  refine ⟨r, by exact_mod_cast hr_one, by exact_mod_cast hrk, by linarith, ?_⟩
  have hr_sq := pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ)) hr_up 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ))] at hr_sq
  calc
    a + b * (r : ℝ) ^ 2 ≤ a + b * (d ^ 2 * k) := by gcongr
    _ = a + (b * d ^ 2) * k := by ring
    _ ≤ a + (Real.sqrt b / 2) * k := by gcongr
    _ ≤ Real.sqrt b * k := by linarith
    _ ≤ Real.sqrt (a + b * (k : ℝ) ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hb.le]
      linarith

end LiLiuRankScale

import LiLiuFrozenConstants

namespace LiLiuPositiveRank

noncomputable def mirrorWidth (r : ℕ) : ℝ := 1 / (16 * (r : ℝ))

noncomputable def mirrorStart (r : ℕ) (i : Fin (2 * r)) : ℝ :=
  3/8 + (i.val : ℝ) * mirrorWidth r

noncomputable def mirrorCell (r : ℕ) (i : Fin (2 * r)) (u : ℝ) : ℝ :=
  mirrorProfile ((u - mirrorStart r i) / mirrorWidth r)

noncomputable def mirrorBump (r : ℕ) (i : Fin (2 * r)) (u : ℝ) : ℝ :=
  (mirrorCell r i u + mirrorCell r i (1 - u)) /
    Real.sqrt (2 * mirrorWidth r * (∫ v : ℝ, mirrorProfile v ^ 2))

noncomputable def mirrorTest (r : ℕ) (a : Fin (2 * r) → ℝ) (u : ℝ) : ℝ :=
  ∑ i, a i * mirrorBump r i u

theorem mirrorWidth_pos {r : ℕ} (hr : 0 < r) : 0 < mirrorWidth r := by
  unfold mirrorWidth
  positivity

theorem mirrorCell_ne_zero_iff {r : ℕ} (hr : 0 < r) (i : Fin (2 * r)) (u : ℝ) :
    mirrorCell r i u ≠ 0 ↔ u ∈ Set.Ioo (mirrorStart r i) (mirrorStart r i + mirrorWidth r) := by
  have hw := mirrorWidth_pos hr
  have hiff : (0 < (u - mirrorStart r i) / mirrorWidth r ∧
      (u - mirrorStart r i) / mirrorWidth r < 1) ↔
      u ∈ Set.Ioo (mirrorStart r i) (mirrorStart r i + mirrorWidth r) := by
    rw [lt_div_iff₀ hw, div_lt_iff₀ hw, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  unfold mirrorCell mirrorProfile
  split_ifs with h
  · simp [hiff.mp h, Real.exp_ne_zero]
  · simp [not_iff_not.mpr hiff |>.mp h]

theorem mirrorCell_left {r : ℕ} (hr : 0 < r) {i : Fin (2 * r)} {u : ℝ}
    (h : mirrorCell r i u ≠ 0) : 3/8 < u ∧ u < 1/2 := by
  obtain ⟨hl, hu⟩ := (mirrorCell_ne_zero_iff hr i u).mp h
  have hw := mirrorWidth_pos hr
  have hi : (i.val : ℝ) + 1 ≤ 2 * r := by exact_mod_cast i.isLt
  have hright := mul_le_mul_of_nonneg_right hi hw.le
  have htotal : 2 * (r : ℝ) * mirrorWidth r = 1/8 := by
    dsimp [mirrorWidth]
    have hr' : (r : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [htotal] at hright
  unfold mirrorStart at hl hu
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg i.val : 0 ≤ (i.val : ℝ)) hw.le]
  · linarith

theorem mirrorCell_unique {r : ℕ} (hr : 0 < r) {i j : Fin (2*r)} {u : ℝ}
    (hi : mirrorCell r i u ≠ 0) (hj : mirrorCell r j u ≠ 0) : i = j := by
  have sep (p q : Fin (2*r)) (hpq : p < q) :
      mirrorStart r p + mirrorWidth r ≤ mirrorStart r q := by
    have hstep : (p.val : ℝ) + 1 ≤ q.val := by exact_mod_cast hpq
    have h := mul_le_mul_of_nonneg_right hstep (mirrorWidth_pos hr).le
    unfold mirrorStart
    linarith
  have hx := (mirrorCell_ne_zero_iff hr i u).mp hi
  have hy := (mirrorCell_ne_zero_iff hr j u).mp hj
  rcases lt_trichotomy i j with h | h | h
  · have hn := lt_of_le_of_lt (sep i j h) hy.1
    exact (lt_asymm hn hx.2).elim
  · exact h
  · have hn := lt_of_le_of_lt (sep j i h) hx.1
    exact (lt_asymm hn hy.2).elim

theorem mirrorBump_cell_or_reflect {r : ℕ} {i : Fin (2*r)} {u : ℝ}
    (h : mirrorBump r i u ≠ 0) :
    mirrorCell r i u ≠ 0 ∨ mirrorCell r i (1 - u) ≠ 0 := by
  by_contra! hz
  exact h (by simp [mirrorBump, hz.1, hz.2])

/-- At a fixed real argument only one mirrored pair can be active. -/
theorem mirrorBump_unique {r : ℕ} (hr : 0 < r) {i j : Fin (2*r)} {u : ℝ}
    (hi : mirrorBump r i u ≠ 0) (hj : mirrorBump r j u ≠ 0) : i = j := by
  rcases mirrorBump_cell_or_reflect hi with h | h <;>
    rcases mirrorBump_cell_or_reflect hj with h' | h'
  · exact mirrorCell_unique hr h h'
  · linarith [(mirrorCell_left hr h).2, (mirrorCell_left hr h').2]
  · linarith [(mirrorCell_left hr h).2, (mirrorCell_left hr h').2]
  · exact mirrorCell_unique hr h h'

theorem mirrorBump_sq_le {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) (u : ℝ) :
    mirrorBump r i u ^ 2 ≤ 8 * (r : ℝ) / (∫ v : ℝ, mirrorProfile v ^ 2) := by
  have hcell (v : ℝ) : mirrorCell r i v ^ 2 ≤ 1 := by
    unfold mirrorCell mirrorProfile
    split_ifs with h
    · have hneg := div_nonpos_of_nonpos_of_nonneg (show (-1 : ℝ) ≤ 0 by norm_num)
        (mul_nonneg h.1.le (sub_nonneg.mpr h.2.le))
      exact pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr hneg)
    · norm_num
  have hn : (mirrorCell r i u + mirrorCell r i (1 - u)) ^ 2 ≤ 1 := by
    by_cases h : mirrorCell r i u = 0
    · simpa [h] using hcell (1-u)
    · have hz : mirrorCell r i (1 - u) = 0 := by
        by_contra hh
        linarith [(mirrorCell_left hr h).2, (mirrorCell_left hr hh).2]
      simpa [hz] using hcell u
  let A := ∫ v : ℝ, mirrorProfile v ^ 2
  have hA : 0 < A := mirror_mass_pos
  have hD : 0 < 2 * mirrorWidth r * A := mul_pos (mul_pos (by norm_num) (mirrorWidth_pos hr)) hA
  change ((mirrorCell r i u + mirrorCell r i (1-u)) / Real.sqrt (2*mirrorWidth r*A))^2 ≤ 8*r/A
  rw [div_pow, Real.sq_sqrt hD.le]
  apply (div_le_iff₀ hD).2
  convert hn using 1
  dsimp [mirrorWidth]
  have hr' : (r : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem mirrorTest_eq_zero_of_outside {r : ℕ} (hr : 0 < r) (a : Fin (2*r) → ℝ)
    {u : ℝ} (hu : u ∉ Set.Icc (3/8 : ℝ) (5/8)) : mirrorTest r a u = 0 := by
  unfold mirrorTest
  apply Finset.sum_eq_zero
  intro i _
  have h0 : mirrorBump r i u = 0 := by
    by_contra hn
    apply hu
    rcases mirrorBump_cell_or_reflect hn with h | h
    · obtain ⟨hl, hh⟩ := mirrorCell_left hr h
      exact ⟨hl.le, by linarith⟩
    · obtain ⟨hl, hh⟩ := mirrorCell_left hr h
      exact ⟨by linarith, by linarith⟩
  simp [h0]

/-- Uniform in both the modulus-dependent direction and the test scale. -/
theorem mirrorTest_sq_le {r : ℕ} (hr : 0 < r) (a : Fin (2*r) → ℝ)
    (ha : (∑ i, a i ^ 2) = 1) (u : ℝ) :
    mirrorTest r a u ^ 2 ≤ 8 * (r : ℝ) / (∫ v : ℝ, mirrorProfile v ^ 2) := by
  classical
  by_cases h : ∃ i, mirrorBump r i u ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hexact : mirrorTest r a u = a i * mirrorBump r i u := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        have hz : mirrorBump r j u = 0 := by
          by_contra hj
          exact hji (mirrorBump_unique hr hj hi)
        simp [hz]
      · simp
    have hx : a i ^ 2 ≤ 1 := by
      rw [← ha]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
    rw [hexact, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hx).trans (mirrorBump_sq_le hr i u)
  · push Not at h
    simp [mirrorTest, h]
    positivity

end LiLiuPositiveRank

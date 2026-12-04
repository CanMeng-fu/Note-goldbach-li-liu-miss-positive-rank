import LiLiuCentralGrid

namespace LiLiuPositiveRank

open MeasureTheory Set

private theorem exists_grid_cell {a δ u : ℝ} {n : ℕ} (hn : 0 < n)
    (hu : u ∈ Icc a (a + n * δ)) :
    ∃ i : ℕ, i < n ∧ u ∈ Icc (a + i * δ) (a + i * δ + δ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hright : u ≤ a + n * δ + δ := by
      simpa only [Nat.cast_succ, add_mul, one_mul, ← add_assoc] using hu.2
    by_cases hlast : a + n * δ ≤ u
    · exact ⟨n, Nat.lt_succ_self _, hlast, hright⟩
    · have hn' : 0 < n := by
        by_contra! hz
        have : n = 0 := Nat.eq_zero_of_le_zero hz
        subst n
        exact hlast (by simpa using hu.1)
      obtain ⟨i, hi, hiu⟩ := ih hn' ⟨hu.1, (lt_of_not_ge hlast).le⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hiu⟩

/-- For a central test vanishing at the left endpoint of every grid cell,
the global derivative energy bounds each squared point value. -/
theorem central_grid_point_sq_le {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Icc (3/8 : ℝ) (5/8))
    (hz : ∀ i : ℕ, i < n → f (3/8 + i * (1/(4*(n : ℝ)))) = 0) (u : ℝ) :
    f u ^ 2 ≤ (1/(4*(n : ℝ))) * (∫ x : ℝ, deriv f x ^ 2) := by
  let δ := 1 / (4 * (n : ℝ))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  change f u ^ 2 ≤ δ * _
  by_cases hu : u ∈ Icc (3/8 : ℝ) (5/8)
  · have hend : 3/8 + n * δ = (5/8 : ℝ) := by dsimp [δ]; field_simp; ring
    obtain ⟨i, hi, hcell⟩ := exists_grid_cell hn (hend.symm ▸ hu)
    have hpt := point_sq_le_cell hf hcell (hz i hi)
    rw [add_sub_cancel_left] at hpt
    apply hpt.trans
    apply mul_le_mul_of_nonneg_left _ hδ
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hδ)]
    have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
    have hdi : Integrable (fun x => deriv f x ^ 2) :=
      ((hf.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
        (by simpa [sq] using (hc.deriv.mul_right (f' := deriv f)))
    exact setIntegral_le_integral hdi (Filter.Eventually.of_forall fun x => sq_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hu (hs h)), zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hδ (integral_nonneg fun x => sq_nonneg _)

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.central_grid_point_sq_le

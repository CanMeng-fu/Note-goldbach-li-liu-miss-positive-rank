import Conjectures.Goldbach.BulkDensityOne
import SingularSublog
import LiLiuCentralRank

namespace LiLiuBulkMass

open Finset Filter MeasureTheory LiLiuPositiveRank

/-- Every ordered pair in the bulk representation sum belongs to the frozen central window. -/
theorem rep_le_true_mass {x n : ℕ} (hx : 100 ≤ x) (hn : n ∈ BulkCircle.target x) :
    BulkCircle.rep x n ≤ trueCentralMass n * n := by
  have htarget := (mem_filter.mp hn).2
  obtain ⟨_, hlo, hhi⟩ := htarget
  have hnpos : 0 < n := by omega
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  rw [trueCentralMass, div_mul_cancel₀ _ hnreal.ne']
  unfold BulkCircle.rep
  change _ ≤ ∑ p ∈ (Ico 1 n).filter (fun p : ℕ =>
    (p : ℝ) / n ∈ Set.Icc (3/8 : ℝ) (5/8)), GoldbachMajorArc.primeWeight p *
      GoldbachMajorArc.primeWeight (n-p)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpband, _⟩ := mem_filter.mp hp
    obtain ⟨hpl, hpu⟩ := (mem_filter.mp hpband).2
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · apply (le_div_iff₀ hnreal).mpr
      have h : 3*n ≤ 8*p := by omega
      have hr : 3*(n : ℝ) ≤ 8*(p : ℝ) := by exact_mod_cast h
      linarith
    · apply (div_le_iff₀ hnreal).mpr
      have h : 8*p ≤ 5*n := by omega
      have hr : 8*(p : ℝ) ≤ 5*(n : ℝ) := by exact_mod_cast h
      linarith
  · intro p _ _
    exact mul_nonneg (BulkCircle.pw_nonneg p) (BulkCircle.pw_nonneg (n-p))

/-- The frozen central-mass threshold eventually lies below every fixed positive scale. -/
theorem eventually_frozen_threshold (K : ℝ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, (∫ t : ℝ, mirrorProfile t ^ 2) * singularSeries n /
      (32 * ((max 1 ⌊(Real.log n)^2⌋₊ : ℕ) : ℝ)) ≤ 1/K := by
  let A := ∫ t : ℝ, mirrorProfile t ^ 2
  have hA : 0 < A := mirror_mass_pos
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [singularSeries_sublog 1 zero_lt_one, hL.eventually_ge_atTop 2,
    hL.eventually_ge_atTop (A*K)] with n hs hn hk
  let L := Real.log (n : ℝ)
  let k := max 1 ⌊L^2⌋₊
  change A * singularSeries n / (32 * (k : ℝ)) ≤ 1/K
  change 2 ≤ L at hn
  change A*K ≤ L at hk
  have hs' : singularSeries n ≤ L := by simpa [L] using hs
  have h3 : 1 ≤ (k : ℝ) := by
    simpa only [Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ k from le_max_left _ _)
  have hfl : (⌊L^2⌋₊ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
  have hlarge : L^2 < (k : ℝ) + 1 := (Nat.lt_floor_add_one (L^2)).trans_le (by linarith only [hfl])
  apply (div_le_div_iff₀ (by linarith only [h3]) hK).mpr
  have h1 := mul_le_mul_of_nonneg_left hs' (mul_nonneg hA.le hK.le)
  have h2 := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ L)
  nlinarith only [h1, h2, hlarge, h3]

end LiLiuBulkMass

#print axioms LiLiuBulkMass.rep_le_true_mass
#print axioms LiLiuBulkMass.eventually_frozen_threshold

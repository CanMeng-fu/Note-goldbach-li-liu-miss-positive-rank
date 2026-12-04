import BulkMinorObstruction

open Finset Filter BulkCircle

namespace LiLiuBulkMass

/-- Each sufficiently large frozen small-mass integer forces a negative minor-arc
coefficient at its own frequency in the block ending at the next integer. -/
theorem pointwise_minor_obstruction :
    ∀ᶠ n : ℕ in atTop, frozenSmall n →
      (minorCoefficient (9*n/10) (n+1) n).re ≤ -(n : ℝ)/73728 := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (block_obstruction.and (frozen_in_smallSet.and eventually_grid))
  filter_upwards [eventually_ge_atTop (10*(x₀+10))] with n hn
  intro hf
  let x := 9*n/10
  have hx : x₀ ≤ x := by dsimp [x]; omega
  obtain ⟨hblock, hsmall, hgrid⟩ := hx₀ x hx
  have hn2 : n ≤ 2*x := by dsimp [x]; omega
  have ht : n ∈ target x := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hf.1, ?_, ?_⟩ <;> dsimp [x] <;> omega
  obtain ⟨hb, _, _, _, hD, _, _⟩ := grid_bounds x hgrid
  have hi : n ∈ Ico (n+1-block x) (n+1) := mem_Ico.mpr ⟨by omega, by omega⟩
  have hneg := (hblock (n+1)).1 n (mem_inter.mpr ⟨hi, hsmall n ht hf⟩)
  have hsize : (n : ℝ) ≤ 128*(length x : ℝ) := by
    exact_mod_cast (show n ≤ 128*length x by omega)
  change (minorCoefficient x (n+1) n).re ≤ -(n : ℝ)/73728
  linarith only [hneg, hsize]

end LiLiuBulkMass

#print axioms LiLiuBulkMass.pointwise_minor_obstruction

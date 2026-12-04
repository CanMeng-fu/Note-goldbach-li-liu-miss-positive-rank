import LiLiuMirrorNorm

namespace LiLiuPositiveRank

open MeasureTheory

/-- The Jacobian for the physical coordinate u = exp(-τ) / N. -/
theorem physical_coordinate_integral {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) :
    (∫ τ : ℝ, (Real.exp (-τ) / N) * g (Real.exp (-τ) / N)) =
      ∫ u in Set.Ioi (0 : ℝ), g u := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hc (τ : ℝ) : Real.exp (-τ) / N = Real.exp (-Real.log N - τ) := by
    rw [show -Real.log (N : ℝ) - τ = -τ - Real.log N by ring,
      Real.exp_sub, Real.exp_log hp]
  simp_rw [hc]
  rw [integral_sub_left_eq_self (fun t : ℝ => Real.exp t * g (Real.exp t)) volume
    (-Real.log N)]
  simpa only [smul_eq_mul] using integral_comp_exp g

/-- Exact norm identity before passage to the L² equivalence class. -/
theorem time_integral_eq_physicalEnergy {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (a : Fin (2*r) → ℝ) :
    let w := fun τ : ℝ => Real.exp (2 * (1/Real.log N) * τ) +
      Real.exp (2 * (1/8 : ℝ) * τ)
    let coord := fun τ : ℝ => Real.exp (-τ) / N
    let f := mirrorTest r a
    let v := fun τ : ℝ => Real.sqrt (coord τ) *
      (f (coord τ)/2 - coord τ * deriv f (coord τ)) / (Real.sqrt (2*Real.pi) * w τ)
    (∫ τ : ℝ, w τ * v τ ^ 2) = physicalEnergy N f := by
  let w := fun τ : ℝ => Real.exp (2 * (1/Real.log N) * τ) + Real.exp (2 * (1/8 : ℝ) * τ)
  let coord := fun τ : ℝ => Real.exp (-τ) / N
  let f := mirrorTest r a
  let D := fun u : ℝ => f u / 2 - u * deriv f u
  let g := fun u : ℝ => physicalWeight N u * D u ^ 2 / (2 * Real.pi)
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hcoord (τ : ℝ) : 0 < coord τ := div_pos (Real.exp_pos _) hp
  have hweight (τ : ℝ) : physicalWeight N (coord τ) = 1 / w τ := by
    have h : (N : ℝ) * coord τ = Real.exp (-τ) := by dsimp [coord]; field_simp
    simp [physicalWeight, h, w]
  have hsq (τ : ℝ) : w τ * (Real.sqrt (coord τ) * D (coord τ) /
      (Real.sqrt (2 * Real.pi) * w τ)) ^ 2 = coord τ * g (coord τ) := by
    dsimp only [g]
    rw [hweight, div_pow, mul_pow, mul_pow, Real.sq_sqrt (hcoord τ).le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hw : 0 < w τ := by dsimp [w]; positivity
    field_simp
  change (∫ τ : ℝ, w τ * (Real.sqrt (coord τ) * D (coord τ) /
      (Real.sqrt (2 * Real.pi) * w τ))^2) = _
  simp_rw [hsq]
  rw [physical_coordinate_integral hN g]
  have hzero (u : ℝ) (hu : u ∉ Set.Ioi (0 : ℝ)) : g u = 0 := by
    have ho : u ∉ Set.Icc (3/8 : ℝ) (5/8) := by
      simp only [Set.mem_Ioi, not_lt] at hu
      intro h
      linarith [h.1]
    simp [g, D, f, mirrorTest_eq_zero_of_outside hr a ho, mirrorTest_deriv_off hr a ho]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact integral_div _ _

end LiLiuPositiveRank

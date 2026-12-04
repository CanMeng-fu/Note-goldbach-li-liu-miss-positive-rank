import LiLiuActualMirrorRank

namespace LiLiuPositiveRank

open MeasureTheory Filter

/-- Uniform in the scale and in the diagonalization. At scale k this gives
the full k indices above one third of the inverse energy budget. -/
theorem mirror_rank_at_every_scale :
    let A := ∫ u : ℝ, mirrorProfile u ^ 2
    let D := ∫ u : ℝ, deriv mirrorProfile u ^ 2
    let a := Real.exp 2 / (2 * Real.pi)
    let U := fun r : ℕ => a * (1 + 256 * (r : ℝ)^2 * D / A)
    ∀ᶠ N : ℕ in atTop,
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := singularSeries N
      let H := Lp ℂ 2 (hardyMeasure N)
      ∀ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
        Summable (fun j => μ j ^ 2) → (∀ j, T (basis j) = (μ j : ℂ) • basis j) →
        trueCentralMass N ≤ A * σ / (32 * k) → HardyMirrorQuadratic N k σ T →
        ∀ r : ℕ, 1 ≤ r → r ≤ k →
          ∃ ix : Fin r → ℕ, Function.Injective ix ∧ ∀ i, σ / (3 * U r) < μ (ix i) := by
  intro A D a U
  have hA : 0 < A := mirror_mass_pos
  have hD : 0 < D := mirror_energy_pos
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨σ₀, h₀, hfloor⟩ := frozen_product_and_floor.2
  filter_upwards [eventual_power_budget A σ₀ hA h₀, eventually_gt_atTop (1 : ℕ)]
    with N hpower hN
  intro k σ H basis μ T hSq hEig hMass hForm r hr hrk
  have hσ : 0 < σ := h₀.trans_le (hfloor N)
  have hPow : 4 * (8 * k / A) * Real.sqrt N * (Real.log N)^2 ≤ σ * N / 4 :=
    hpower.trans (by gcongr; exact hfloor N)
  obtain ⟨J, hJ⟩ := central_rayleigh_tests hN.le (hr.trans hrk) hA hMass hPow
    (physicalTests_of_mirror_identities hN
      (mirror_identities_of_hardy_quadratic (by omega) hForm)) r hr hrk
  have hU : 0 < U r := by dsimp [U]; positivity
  let t := σ / (3 * U r)
  have ht : 0 < t := by dsimp [t]; positivity
  apply rank_from_positive_tests basis μ T hEig hSq J ht
  intro x hx
  obtain ⟨hn, hq⟩ := hJ x hx
  have hnorm : ‖J x‖ ^ 2 ≤ U r := hn.trans_eq (by dsimp [U, a, D, A]; ring)
  have hprice : t * U r = σ / 3 := by dsimp [t]; field_simp
  have hbound := mul_le_mul_of_nonneg_left hnorm ht.le
  rw [hprice] at hbound
  linarith

end LiLiuPositiveRank

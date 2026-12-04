import LiLiuMirrorPhysical
import LiLiuHardyVector
import LiLiuMirrorChangeOfVariables

namespace LiLiuPositiveRank

open MeasureTheory ArithmeticFunction Finset Filter

noncomputable def mirrorPhysicalForm (N r : ℕ) (σ : ℝ) (x : Fin (2*r) → ℝ) : ℝ :=
  let f := mirrorTest r x
  σ * (∫ u : ℝ, f u * f (1-u)) -
    (∑ m ∈ (Ico 1 N).filter (fun m => Nat.Coprime m N),
      vonMangoldt m * vonMangoldt (N-m) * f ((m : ℝ)/N) * f (((N-m : ℕ) : ℝ)/N)) / N

/-- Each reflected prime-power contribution is nonnegative, including for signed tests. -/
theorem mirror_quadratic_le_sigma {N r : ℕ} {σ X : ℝ} (hN : 0 < N) (hr : 0 < r)
    (x : Fin (2*r) → ℝ) (hx : (∑ i, x i ^ 2) = 1)
    (hX : X = mirrorPhysicalForm N r σ x) : X ≤ σ := by
  let f := mirrorTest r x
  have hMass : (∫ u : ℝ, f u * f (1-u)) = 1 := by
    simpa only [f, mirrorTest_reflect, ← sq, mirrorTest_mass hr] using hx
  rw [hX]
  change σ * (∫ u : ℝ, f u * f (1-u)) - _ ≤ σ
  rw [hMass, mul_one]
  apply sub_le_self
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro m hm
  have hmN := (mem_Ico.mp (mem_filter.mp hm).1).2.le
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have href : (((N-m : ℕ) : ℝ)/N) = 1 - (m : ℝ)/N := by
    rw [Nat.cast_sub hmN, sub_div, div_self hn]
  rw [href, mirrorTest_reflect, mul_assoc _ (mirrorTest r x _), ← sq]
  exact mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) (sq_nonneg _)

theorem hardyVectorMap_norm_physical {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (x : Fin (2*r) → ℝ) :
    ‖hardyVectorMap N r hN hr x‖ ^ 2 = physicalEnergy N (mirrorTest r x) :=
  (hardyVectorMap_norm_sq N r hN hr x).trans (time_integral_eq_physicalEnergy hN hr x)

/-- The remaining test identity refers to the actual vector in the frozen weighted space. -/
def HardyMirrorQuadratic (N k : ℕ) (σ : ℝ)
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N)) : Prop :=
  ∀ (hN : 0 < N) (r : ℕ) (hr : 0 < r), r ≤ k → ∀ x,
    let v := hardyVectorMap N r hN hr x
    (inner ℂ v (T v)).re = mirrorPhysicalForm N r σ x

theorem mirror_identities_of_hardy_quadratic {N k : ℕ} (hN : 0 < N) {σ : ℝ}
    {T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N)}
    (hq : HardyMirrorQuadratic N k σ T) : MirrorPhysicalIdentities N k σ T := by
  intro r hr hrk
  refine ⟨hardyVectorMap N r hN hr, fun x => ?_⟩
  exact ⟨hardyVectorMap_norm_physical hN hr x, hq hN r hr hrk x⟩

/-- Partial rank on the frozen Hardy space using only the diagonalization and test form. -/
theorem actual_mirror_high_cutoff_partial_rank :
    let A := ∫ v : ℝ, mirrorProfile v ^ 2
    let D := ∫ v : ℝ, deriv mirrorProfile v ^ 2
    let U := fun k : ℕ => Real.exp 2 / (2 * Real.pi) * (1 + 256 * (k : ℝ)^2 * D / A)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := singularSeries N
      let H := Lp ℂ 2 (hardyMeasure N)
      ∀ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
        Summable (fun j => μ j ^ 2) → (∀ j, T (basis j) = (μ j : ℂ) • basis j) →
        trueCentralMass N ≤ A * σ / (32 * k) → HardyMirrorQuadratic N k σ T →
        ∃ r : ℕ, c * Real.sqrt (k : ℝ) ≤ (r : ℝ) ∧
          ∃ ix : Fin r → ℕ, Function.Injective ix ∧
            ∀ i, σ / (4 * Real.sqrt (U k)) < μ (ix i) := by
  obtain ⟨c, hc, h⟩ := mirror_physical_high_cutoff_partial_rank.{0}
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with N hRank hN
  dsimp only
  intro basis μ T hs he hm hq
  exact hRank basis μ T hs he hm (mirror_identities_of_hardy_quadratic hN hq)

end LiLiuPositiveRank

import LiLiuPositiveRank
import LiLiuReflectedPrimePowers
import LiLiuFrozenConstants

namespace LiLiuPositiveRank

open Finset ArithmeticFunction Filter

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Central mass with the same prime weights and interval as the frozen statement. -/
noncomputable def trueCentralMass (N : ℕ) : ℝ :=
  (∑ m ∈ (Ico 1 N).filter (fun m : ℕ =>
      (m : ℝ) / N ∈ Set.Icc (3/8 : ℝ) (5/8)),
    (if m.Prime then Real.log m else 0) *
    (if (N-m).Prime then Real.log (N-m : ℕ) else 0)) / N

/-- Norm, support, size and physical counting identity needed for the mirror tests. -/
def PhysicalTests (N k : ℕ) (a b A σ : ℝ) (T : E →L[ℂ] E) : Prop :=
       ∀ r : ℕ, 1 ≤ r → r ≤ k → ∃ J : (Fin (2 * r) → ℝ) →ₗ[ℝ] E,
        ∀ x, (∑ i, x i ^ 2) = 1 → ∃ W : ℕ → ℝ,
          ‖J x‖ ^ 2 ≤ a + b * (r : ℝ)^2 ∧
          (∀ m ∈ Ico 1 N, W m ≤ 8 * (r : ℝ) / A) ∧
          (∀ m ∈ Ico 1 N, (m : ℝ)/N ∉ Set.Icc (3/8 : ℝ) (5/8) → W m = 0) ∧
          (inner ℂ (J x) (T (J x))).re =
            σ - (∑ m ∈ Ico 1 N, W m * vonMangoldt m * vonMangoldt (N-m))/N

omit [IsScalarTower ℝ ℂ E] in
theorem central_rayleigh_tests {N k : ℕ} {a b A σ : ℝ} {T : E →L[ℂ] E}
    (hN : 1 ≤ N) (hkpos : 0 < k) (hA : 0 < A)
    (hMass : trueCentralMass N ≤ A * σ / (32 * k))
    (hPower : 4 * (8 * k / A) * Real.sqrt N * (Real.log N)^2 ≤ σ * N / 4)
    (hTests : PhysicalTests N k a b A σ T) :
    ∀ r : ℕ, 1 ≤ r → r ≤ k → ∃ J : (Fin (2*r) → ℝ) →ₗ[ℝ] E,
      ∀ x, (∑ i, x i ^ 2) = 1 →
        ‖J x‖ ^ 2 ≤ a + b * (r : ℝ)^2 ∧ σ/2 ≤ (inner ℂ (J x) (T (J x))).re := by
  intro r hr hrk
  obtain ⟨J, hJ⟩ := hTests r hr hrk
  refine ⟨J, ?_⟩
  intro x hx
  obtain ⟨W, hn, hW, hS, hPhysical⟩ := hJ x hx
  refine ⟨hn, ?_⟩
  rw [hPhysical]
  let P := fun m : ℕ => (m : ℝ)/N ∈ Set.Icc (3/8 : ℝ) (5/8)
  let B := 8 * (k : ℝ) / A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hWk : ∀ m ∈ Ico 1 N, W m ≤ B := by
    intro m hm
    apply (hW m hm).trans
    dsimp [B]
    gcongr
  apply residual_lower_of_small_central_mass N hN P W B σ hB hWk hS _ hPower
  unfold trueCentralMass at hMass
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hNr).mp hMass) hB
  calc
    _ ≤ B * (A * σ / (32 * k) * N) := h
    _ = σ * N / 4 := by dsimp [B]; field_simp; ring

/-- The constants precede the Hilbert space, which may vary with N. -/
theorem central_partial_rank (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E],
    ∀ (N : ℕ) (A σ : ℝ) (basis : HilbertBasis ℕ ℂ E) (μ : ℕ → ℝ)
      (T : E →L[ℂ] E), 1 ≤ N → 0 < A → 0 < σ →
      Summable (fun j => μ j ^ 2) → (∀ j, T (basis j) = (μ j : ℂ) • basis j) →
      trueCentralMass N ≤ A * σ / (32 * k) →
      4 * (8 * k / A) * Real.sqrt N * (Real.log N) ^ 2 ≤ σ * N / 4 →
      PhysicalTests N k a b A σ T →
      ∃ r : ℕ, c * Real.sqrt (k : ℝ) ≤ (r : ℝ) ∧
        ∃ ix : Fin r → ℕ, Function.Injective ix ∧
          ∀ i, σ / (4 * Real.sqrt (a + b * (k : ℝ)^2)) < μ (ix i) := by
  obtain ⟨c, hc, K, hRank⟩ := high_cutoff_partial_rank.{u, 0} a b ha hb
  refine ⟨c, hc, K, ?_⟩
  intro k hk hkpos E _ _ _ _ N A σ basis μ T hN hA hσ hSq hEig hMass hPower hTests
  apply hRank k hk basis μ T σ hσ hSq hEig
  exact central_rayleigh_tests hN hkpos hA hMass hPower hTests

/-- The modulus-dependent floor, prime mass, and singular series agree with
the frozen arithmetic data. The Hardy realization and physical test identity
are supplied separately; the multiplicity obtained here is c times sqrt k. -/
theorem eventual_central_partial_rank (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let A := ∫ u : ℝ, mirrorProfile u ^ 2
      let σ := singularSeries N
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
        (basis : HilbertBasis ℕ ℂ E) (μ : ℕ → ℝ) (T : E →L[ℂ] E),
        Summable (fun j => μ j ^ 2) → (∀ j, T (basis j) = (μ j : ℂ) • basis j) →
        trueCentralMass N ≤ A * σ / (32 * k) → PhysicalTests N k a b A σ T →
        ∃ r : ℕ, c * Real.sqrt (k : ℝ) ≤ (r : ℝ) ∧
          ∃ ix : Fin r → ℕ, Function.Injective ix ∧
            ∀ i, σ / (4 * Real.sqrt (a + b * (k : ℝ)^2)) < μ (ix i) := by
  obtain ⟨c, hc, K, hRank⟩ := central_partial_rank.{u} a b ha hb
  obtain ⟨σ₀, hσ₀, hFloor⟩ := frozen_product_and_floor.2
  let A := ∫ u : ℝ, mirrorProfile u ^ 2
  have hA : 0 < A := mirror_mass_pos
  have hk : Tendsto (fun N : ℕ => ⌊(Real.log N)^2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hk.eventually_ge_atTop K, eventual_power_budget A σ₀ hA hσ₀,
    eventually_ge_atTop (1 : ℕ)] with N hK hpower hN
  dsimp only
  intro E _ _ _ _ basis μ T hSq hEig hSmall hTests
  apply hRank _ (hK.trans (le_max_right _ _)) (by omega) N A (singularSeries N)
    basis μ T hN hA (hσ₀.trans_le (hFloor N)) hSq hEig hSmall _ hTests
  exact hpower.trans (by gcongr; exact hFloor N)

/-- The high cutoff uses exactly the mass, derivative energy and U from the task.
Only the tested Hardy realization remains as an input to this partial-rank bound. -/
theorem mirror_high_cutoff_partial_rank :
    let A := ∫ u : ℝ, mirrorProfile u ^ 2
    let D := ∫ u : ℝ, deriv mirrorProfile u ^ 2
    let a := Real.exp 2 / (2 * Real.pi)
    let U := fun k : ℕ => a * (1 + 256 * (k : ℝ)^2 * D / A)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := singularSeries N
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
        (basis : HilbertBasis ℕ ℂ E) (μ : ℕ → ℝ) (T : E →L[ℂ] E),
        Summable (fun j => μ j ^ 2) → (∀ j, T (basis j) = (μ j : ℂ) • basis j) →
        trueCentralMass N ≤ A * σ / (32 * k) →
        PhysicalTests N k a (a * 256 * D / A) A σ T →
        ∃ r : ℕ, c * Real.sqrt (k : ℝ) ≤ (r : ℝ) ∧
          ∃ ix : Fin r → ℕ, Function.Injective ix ∧
            ∀ i, σ / (4 * Real.sqrt (U k)) < μ (ix i) := by
  let A := ∫ u : ℝ, mirrorProfile u ^ 2
  let D := ∫ u : ℝ, deriv mirrorProfile u ^ 2
  let a := Real.exp 2 / (2 * Real.pi)
  have hA : 0 < A := mirror_mass_pos
  have hD : 0 < D := mirror_energy_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < a * 256 * D / A := by positivity
  have hU (k : ℕ) : a * (1 + 256 * (k : ℝ)^2 * D / A) =
      a + (a * 256 * D / A) * k^2 := by ring
  obtain ⟨c, hc, hn⟩ := eventual_central_partial_rank.{u} a _ ha hb
  refine ⟨c, hc, ?_⟩
  filter_upwards [hn] with N hN
  dsimp only
  intro E _ _ _ _ basis μ T hSq hEig hMass hTest
  obtain ⟨r, hr, ix, hinj, hix⟩ := hN basis μ T hSq hEig hMass hTest
  refine ⟨r, hr, ix, hinj, fun i => ?_⟩
  change singularSeries N / (4 * Real.sqrt (a * (1 + 256 * _ * D / A))) < μ (ix i)
  rw [hU]
  exact hix i

end LiLiuPositiveRank

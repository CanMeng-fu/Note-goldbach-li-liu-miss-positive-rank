import LiLiuModeElimination
import LiLiuSpectralBound
import LiLiuRankScale

namespace LiLiuPositiveRank

universe u v

section Hilbert

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- A strict Rayleigh inequality on a real test space forces complex multiplicity. -/
theorem rank_from_positive_tests (basis : HilbertBasis ι ℂ E) (μ : ι → ℝ)
    (T : E →L[ℂ] E) (hEig : ∀ j, T (basis j) = (μ j : ℂ) • basis j)
    (hSq : Summable (fun j => μ j ^ 2)) {r : ℕ}
    (J : (Fin (2 * r) → ℝ) →ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hTest : ∀ x, (∑ i, x i ^ 2) = 1 →
      t * ‖J x‖ ^ 2 < (inner ℂ (J x) (T (J x))).re) :
    ∃ ix : Fin r → ι, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  classical
  let hi := finite_high_modes_of_summable_sq μ ht hSq
  apply exists_high_indices_of_card_le μ hi
  by_contra! hcard
  let S := hi.toFinset
  let coord (j : S) : (Fin (2 * r) → ℝ) →ₗ[ℝ] ℂ :=
    (((innerSL ℂ (basis j.val)).toLinearMap.restrictScalars ℝ).comp J)
  obtain ⟨x, hx, hzero⟩ := exists_unit_kernel (ι := S)
    (by simpa [S] using hcard) (LinearMap.pi coord)
  have hkill (j : ι) (hj : t < μ j) : ‖inner ℂ (basis j) (J x)‖ ^ 2 = 0 := by
    let i : S := ⟨j, hi.mem_toFinset.mpr hj⟩
    have hz : inner ℂ (basis j) (J x) = 0 := congrFun hzero i
    simp [hz]
  have hUpper := spectral_sum_le_of_high_modes_zero μ
    (fun j => ‖inner ℂ (basis j) (J x)‖ ^ 2) ht.le
    (fun _ => sq_nonneg _) (spectral_weights_hasSum basis (J x)) le_rfl
    (spectral_residual_hasSum basis μ T hEig (J x)) hkill
  exact (not_lt_of_ge hUpper) (hTest x hx)

/-- On a modulus satisfying the moment and norm estimates at all scales up to k,
at least a constant times sqrt k eigenindices exceed the original high cutoff. -/
theorem high_cutoff_partial_rank (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {ι : Type v},
    ∀ (basis : HilbertBasis ι ℂ E) (μ : ι → ℝ) (T : E →L[ℂ] E) (σ : ℝ),
      0 < σ → Summable (fun j => μ j ^ 2) →
      (∀ j, T (basis j) = (μ j : ℂ) • basis j) →
      (∀ r : ℕ, 1 ≤ r → r ≤ k → ∃ J : (Fin (2 * r) → ℝ) →ₗ[ℝ] E,
        ∀ x, (∑ i, x i ^ 2) = 1 →
          ‖J x‖ ^ 2 ≤ a + b * (r : ℝ) ^ 2 ∧
          σ / 2 ≤ (inner ℂ (J x) (T (J x))).re) →
      ∃ r : ℕ, c * Real.sqrt (k : ℝ) ≤ (r : ℝ) ∧
        ∃ ix : Fin r → ι, Function.Injective ix ∧
          ∀ i, σ / (4 * Real.sqrt (a + b * (k : ℝ) ^ 2)) < μ (ix i) := by
  obtain ⟨c, hc, K, hScale⟩ := LiLiuRankScale.exists_large_scale a b ha hb
  refine ⟨c, hc, K, ?_⟩
  intro k hk E _ _ _ _ ι basis μ T σ hσ hSq hEig hTest
  obtain ⟨r, hr₁, hrk, hcount, hU⟩ := hScale k hk
  obtain ⟨J, hJ⟩ := hTest r hr₁ hrk
  have hpos : 0 < Real.sqrt (a + b * (k : ℝ) ^ 2) := by positivity
  let t := σ / (4 * Real.sqrt (a + b * (k : ℝ) ^ 2))
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨r, hcount, rank_from_positive_tests basis μ T hEig hSq J ht ?_⟩
  intro x hx
  obtain ⟨hnorm, hres⟩ := hJ x hx
  have hmul := mul_le_mul_of_nonneg_left (hnorm.trans hU) ht.le
  have hprice : t * Real.sqrt (a + b * (k : ℝ) ^ 2) = σ / 4 := by
    dsimp [t]
    field_simp
  rw [hprice] at hmul
  linarith


/-- The real part of the form of T minus t times the identity. -/
noncomputable def shiftedForm (T : E →L[ℂ] E) (t : ℝ) (v w : E) : ℝ :=
  (inner ℂ v (T w)).re - t * (inner ℂ v w).re

/-- The auxiliary test map may already include any desired real rescaling.
All three block estimates refer to the same coefficient vector and modulus. -/
theorem full_rank_of_mixed_blocks (basis : HilbertBasis ι ℂ E) (μ : ι → ℝ)
    (T : E →L[ℂ] E) (hEig : ∀ j, T (basis j) = (μ j : ℂ) • basis j)
    (hSq : Summable (fun j => μ j ^ 2)) {k : ℕ}
    (J K : (Fin (2 * k) → ℝ) →ₗ[ℝ] E) {t A D B : ℝ}
    (ht : 0 < t) (hMargin : A + D < B)
    (hBlocks : ∀ x, (∑ i, x i ^ 2) = 1 →
      -A ≤ shiftedForm T t (J x) (J x) ∧
      -D ≤ shiftedForm T t (K x) (K x) ∧
      B ≤ shiftedForm T t (J x) (K x) + shiftedForm T t (K x) (J x)) :
    ∃ ix : Fin k → ι, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  apply rank_from_positive_tests basis μ T hEig hSq (J + K) ht
  intro x hx
  obtain ⟨hJ, hK, hMix⟩ := hBlocks x hx
  have hExpand : shiftedForm T t (J x + K x) (J x + K x) =
      shiftedForm T t (J x) (J x) + shiftedForm T t (K x) (K x) +
      (shiftedForm T t (J x) (K x) + shiftedForm T t (K x) (J x)) := by
    simp only [shiftedForm, map_add, inner_add_left, inner_add_right, Complex.add_re]
    ring
  have hpos : 0 < shiftedForm T t (J x + K x) (J x + K x) := by linarith
  rw [LinearMap.add_apply, norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact sub_pos.mp hpos

end Hilbert

end LiLiuPositiveRank

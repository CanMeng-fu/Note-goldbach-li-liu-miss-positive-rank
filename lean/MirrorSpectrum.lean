import ConditionalGoldbach.Proofs.QuadraticIdentity
import PhysicalCountBridge
import PhysicalSignedBridge
import MirrorRieszBridge
import HardyBridge

namespace LiLiuMirrorSpectrum

open MeasureTheory Filter LiLiuPositiveRank

theorem actual_physical_quadratic (N k : ℕ) [NeZero N] (heven : Even N)
    (hl : Real.exp 10 < (N : ℝ)) (hg : frozenLocalGRH N)
    (ha : ConditionalGoldbach.alpha N < ConditionalGoldbach.beta) :
    HardyMirrorQuadratic N k (singularSeries N) (ConditionalGoldbach.residualOperator ha N) := by
  apply LiLiuPhysicalSignedBridge.hardyMirrorQuadratic_of_weight_formula
  intro hN r hr _ x hφ
  let f := mirrorTest r x
  have hR := LiLiuMirrorRieszBridge.rieszVector_scaled_mirror_of_isWeight N r hN hl hr
    1 x f hφ (fun u => (one_mul (f u)).symm)
  rw [one_smul] at hR
  have h := congrArg Complex.re ((ConditionalGoldbach.theorem_7_1 N heven hl hg f hφ ha).1)
  rw [hR, Complex.ofReal_re] at h
  rw [← LiLiuHardyBridge.singularSeries_agrees N]
  exact h.symm.trans (LiLiuPhysicalCountBridge.form_agrees N hr x)

/-- The frozen measure and kernel, the actual arithmetic operator and its full
spectral data; the positive superlevel count here is at least c sqrt k. -/
theorem actual_partial_spectrum :
    let A := ∫ u : ℝ, mirrorProfile u^2
    let D := ∫ u : ℝ, deriv mirrorProfile u^2
    let U := fun k : ℕ => Real.exp 2 / (2 * Real.pi) * (1 + 256*(k : ℝ)^2*D/A)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := singularSeries N
      let H := Lp ℂ 2 (hardyMeasure N)
      Even N → Real.exp 10 < (N : ℝ) → frozenLocalGRH N →
      trueCentralMass N ≤ A*σ/(32*k) →
      ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
        frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
        Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j : ℂ) • basis j) ∧
        ∃ r : ℕ, c * Real.sqrt (k : ℝ) ≤ (r : ℝ) ∧
          ∃ ix : Fin r → ℕ, Function.Injective ix ∧ ∀ i, σ / (4 * Real.sqrt (U k)) < μ (ix i) := by
  obtain ⟨c, hc, h⟩ := actual_mirror_high_cutoff_partial_rank
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with N hN
  intro _ k σ H heven hl hg hm
  obtain ⟨hlarge, _, ha⟩ := ConditionalGoldbach.large_parameters hl
  let T := ConditionalGoldbach.residualOperator ha N
  obtain ⟨_,_,hcompact,hsa,_,⟨sp⟩,_⟩ := ConditionalGoldbach.proposition_5_3 N heven hl hg ha
  have hreal : frozenRealizes N T := LiLiuHardyBridge.realizes_of_upstream_pairing N
    (by omega) hg T (ConditionalGoldbach.proposition_5_4_kernel_pairing N heven hl hg ha)
  exact ⟨sp.basis, sp.values, T, hreal, hcompact, hsa, sp.squareSummable, sp.diagonal,
    hN sp.basis sp.values T sp.squareSummable sp.diagonal hm
      (actual_physical_quadratic N _ heven hl hg ha)⟩

end LiLiuMirrorSpectrum

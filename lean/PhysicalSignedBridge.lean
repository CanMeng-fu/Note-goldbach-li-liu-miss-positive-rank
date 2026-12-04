import ConditionalGoldbach.Definitions.Weights
import LiLiuMirrorPolarization

namespace LiLiuPhysicalSignedBridge

open MeasureTheory LiLiuPositiveRank

theorem hardyMirrorQuadratic_of_weight_formula {N k : ℕ} {σ : ℝ}
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N))
    (hf : ∀ (hN : 0 < N) (r : ℕ) (hr : 0 < r), r ≤ k →
      ∀ x : Fin (2*r) → ℝ, ConditionalGoldbach.IsWeight (mirrorTest r x) →
      let v := hardyVectorMap N r hN hr x
      (inner ℂ v (T v)).re = mirrorPhysicalForm N r σ x) : HardyMirrorQuadratic N k σ T := by
  apply hardyMirrorQuadratic_of_nonnegative
  intro hN r hr hrk x hx
  by_cases hz : x = 0
  · subst x
    simp [mirrorPhysicalForm_reflected hN hr, mirrorTest]
  obtain ⟨c, hc, had⟩ := mirrorTest_admissible_after_scaling hr x hx hz
  have h := hf hN r hr hrk (c • x) had
  dsimp only at h ⊢
  rw [map_smul, real_smul_operator_form, mirrorPhysicalForm_smul hN hr] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hc.ne') h

end LiLiuPhysicalSignedBridge

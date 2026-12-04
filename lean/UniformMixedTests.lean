import Mathlib

namespace LiLiuPositiveRank

/-- Pointwise nonzero real pairings on the coefficient sphere give a uniform
strict lower bound after normalizing both Hilbert space vectors. -/
theorem uniform_mixed_tests {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedSpace ℝ E] (G : Set E)
    (J : (Fin m → ℝ) →ₗ[ℝ] E) (T : E →L[ℂ] E)
    (hsep : ∀ x, ‖x‖ = 1 → ∃ v ∈ G, (inner ℂ (J x) (T v)).re ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ = 1 → ∃ v ∈ G,
      δ * ‖J x‖ * ‖v‖ < |(inner ℂ (J x) (T v)).re| := by
  let U : Set (ℝ × (Fin m → ℝ)) := {p | ∃ v ∈ G,
    p.1 * ‖J p.2‖ * ‖v‖ < |(inner ℂ (J p.2) (T v)).re|}
  have hJ : Continuous (fun p : ℝ × (Fin m → ℝ) => J p.2) :=
    J.continuous_of_finiteDimensional.comp continuous_snd
  have ho : IsOpen U := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro p ⟨v, hv, hp⟩
    refine ⟨{q | q.1 * ‖J q.2‖ * ‖v‖ < |(inner ℂ (J q.2) (T v)).re|},
      fun q hq => ⟨v, hv, hq⟩, ?_, hp⟩
    exact isOpen_lt ((continuous_fst.mul hJ.norm).mul continuous_const)
      (Complex.continuous_re.comp (hJ.inner continuous_const)).abs
  let S := Metric.sphere (0 : Fin m → ℝ) 1
  have hsub : ({0} : Set ℝ) ×ˢ S ⊆ U := by
    rintro ⟨a, x⟩ ⟨ha, hx⟩
    obtain ⟨v, hv, h⟩ := hsep x (by simpa [S, Metric.mem_sphere] using hx)
    exact ⟨v, hv, by simpa [show a = 0 from ha] using abs_pos.mpr h⟩
  obtain ⟨W, V, hW, _, hzero, hS, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) ho hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 (hzero (Set.mem_singleton 0))
  have hmem : ε / 2 ∈ W := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  refine ⟨ε/2, half_pos hε, ?_⟩
  intro x hx
  have hxS : x ∈ S := by simpa [S, Metric.mem_sphere] using hx
  exact hWV (show (ε/2, x) ∈ W ×ˢ V from ⟨hmem, hS hxS⟩)

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.uniform_mixed_tests

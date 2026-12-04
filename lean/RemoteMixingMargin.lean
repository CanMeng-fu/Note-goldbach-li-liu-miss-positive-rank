import RemoteDetection
import UniformMixedTests
import DilationRank

namespace LiLiuRemoteDetection

open Filter Set MeasureTheory ConditionalGoldbach GoldbachSpectral435
open GoldbachSpectral435.PhysicalTests LiLiuPositiveRank

noncomputable def centralMap {N r : ℕ} [NeZero N] (hl : Real.exp 10 < (N:ℝ)) (hr : 0 < r) :
    (Fin (2*r) → ℝ) →ₗ[ℝ] HardySpace (alpha N) beta :=
  let F : (Fin (2*r) → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := mirrorTest r
      map_add' := fun x y => funext (mirrorTest_add_coeff x y)
      map_smul' := fun c x => funext (mirrorTest_smul_coeff c x) }
  LiLiuDilationBridge.testFamily (NeZero.pos N) (sample_line hl) F (fun x => mirrorWeight hr x)

/-- At a fixed cutoff the same dilation and strictly positive normalized
coupling work for the entire central coefficient sphere. -/
theorem eventually_remote_mixing_margin :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      Even N → Real.exp 10 < (N:ℝ) → frozenLocalGRH N →
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2) * LiLiuPositiveRank.singularSeries N / (32*k) →
      ∀ (ha : alpha N < beta) (r : ℕ) (hr : 0 < r), r ≤ k →
      ∀ R : ℕ, ∃ (d : ℕ) (hd : 0 < d) (δ : ℝ), 0 < δ ∧ ∀ x : Fin (2*r) → ℝ, ‖x‖ = 1 →
      ∃ (g : ℝ → ℝ) (wg : FiniteModelWeight g), tsupport g ⊆ Ioi ((R:ℝ)/(d*N:ℕ)) ∧
        let u := testVector N N (NeZero.pos N) (mirrorTest r x) (mirrorWeight hr x)
        let v := testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g wg
        δ * ‖u‖ * ‖v‖ < |(inner ℂ u (residualOperator ha N v)).re| := by
  classical
  filter_upwards [eventually_remote_detection] with N det
  intro instN k he hl hg hm ha r hr hk R
  obtain ⟨d,hd,h⟩ := det he hl hg hm ha r hr hk R
  let J := centralMap hl hr
  let G : Set (HardySpace (alpha N) beta) := {v | ∃ (g : ℝ → ℝ) (wg : FiniteModelWeight g),
    tsupport g ⊆ Ioi ((R:ℝ)/(d*N:ℕ)) ∧ testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g wg = v}
  have sep : ∀ x, ‖x‖ = 1 → ∃ v ∈ G, (inner ℂ (J x) (residualOperator ha N v)).re ≠ 0 := by
    intro x hx
    have nz : x ≠ 0 := fun e => by simp [e] at hx
    obtain ⟨g,w,s,v⟩ := h x nz
    exact ⟨_,⟨g,w,s,rfl⟩,v⟩
  obtain ⟨δ,pos,margin⟩ := uniform_mixed_tests G J (residualOperator ha N) sep
  refine ⟨d,hd,δ,pos,?_⟩
  intro x hx
  obtain ⟨v,⟨g,w,s,rfl⟩,p⟩ := margin x hx
  exact ⟨g,w,s,p⟩

end LiLiuRemoteDetection

#print axioms LiLiuRemoteDetection.eventually_remote_mixing_margin

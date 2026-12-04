import RemoteNullBlock
import RemoteMixingMargin
import PhysicalDisjointOrthogonal

namespace LiLiuRemoteNull

open Filter Set MeasureTheory ConditionalGoldbach GoldbachSpectral435
open GoldbachSpectral435.PhysicalTests LiLiuPositiveRank LiLiuRemoteDetection

/-- A common far block is orthogonal to every near test, has identically zero
residual quadratic form, and detects the central coefficient sphere with a
strictly positive normalized margin depending on the modulus and cutoff. -/
theorem eventually_hardy_null_block :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      Even N → ∀ (hl : Real.exp 10 < (N:ℝ)), frozenLocalGRH N →
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2) * LiLiuPositiveRank.singularSeries N / (32*k) →
      ∀ (ha : alpha N < beta) (r : ℕ) (hr : 0 < r), r ≤ k →
      ∀ R : ℕ, ∃ (d : ℕ) (hd : 0 < d) (W : Submodule ℝ (ℝ → ℝ))
        (wf : ∀ g : W, FiniteModelWeight (g : ℝ → ℝ)) (δ : ℝ), 0 < δ ∧
        let v := fun g : W => testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g (wf g)
        (∀ g : W, tsupport (g : ℝ → ℝ) ⊆ Ioi ((R:ℝ)/(d*N:ℕ))) ∧
        (∀ g : W, inner ℂ (v g) (residualOperator ha N (v g)) = 0) ∧
        (∀ (f : ℝ → ℝ) (hf : FiniteModelWeight f) (g : W),
          inner ℂ (testVector N N (NeZero.pos N) f hf) (v g) = 0) ∧
        ∀ x : Fin (2*r) → ℝ, ‖x‖ = 1 → ∃ g : W,
          δ * ‖centralMap hl hr x‖ * ‖v g‖ < |(inner ℂ (centralMap hl hr x) (residualOperator ha N (v g))).re| := by
  classical
  filter_upwards [eventually_separating_null_block] with N avail
  intro instN k he hl hg hm ha r hr hk R
  obtain ⟨d,hd,U,wf,_,_,sU,null,detect⟩ := avail he hl hg hm ha r hr hk (max R N)
  let W := supportedWeights U
  have s (g : W) := g.property.2.trans sU
  let v := fun g : W => testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g (wf g)
  let J := centralMap hl hr
  let T := residualOperator ha N
  have sep : ∀ x, ‖x‖ = 1 → ∃ z ∈ Set.range v, (inner ℂ (J x) (T z)).re ≠ 0 := by
    intro x hx
    obtain ⟨g,good⟩ := detect x (fun e => by simp [e] at hx)
    exact ⟨v g,⟨g,rfl⟩,good⟩
  obtain ⟨δ,pos,margin⟩ := uniform_mixed_tests (Set.range v) J T sep
  refine ⟨d,hd,W,wf,δ,pos,(fun g => (s g).trans (Ioi_subset_Ioi ?_)),null,?_,?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left R N) (by positivity)
  · intro f hf g
    apply testVector_inner_eq_zero_of_remote_support hd hl ha f g hf (wf g)
    apply (s g).trans (Ioi_subset_Ioi ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right R N) (by positivity)
  · intro x hx
    obtain ⟨_,⟨g,rfl⟩,good⟩ := margin x hx
    exact ⟨g,good⟩

end LiLiuRemoteNull

#print axioms LiLiuRemoteNull.eventually_hardy_null_block

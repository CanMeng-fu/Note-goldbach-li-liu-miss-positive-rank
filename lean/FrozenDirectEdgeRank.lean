import FrozenEdgeDeterminantRank
import RemoteDirectEdgeKernel

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

/-- The full frozen rank follows from the signed scalar sum with one
explicit Fourier factor per endpoint and a common preselected height mesh. -/
theorem direct_edge_bound_suffices {δ ρ γ D : ℝ} (hδ : 0<δ) (hρ : 0<ρ) (hρ' : ρ<1)
    (hγ : 0<γ) (hD : 4<D) :
    ∃ f : ℕ → ℝ×ℕ×ℕ, ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          EdgeCorrelationBound (@directEdgeCorrelation) δ ρ γ D c h f N k) → Goal) := by
  obtain ⟨K,hK,hs⟩ := eventually_direct_edge_sample (by linarith : 1≤D) hγ (by norm_num : (0:ℝ)<64)
  let P (N : ℕ) (u : ℝ×ℕ×ℕ) :=
    let L := Real.log N
    let T := ⌊(N:ℝ)/L^16⌋₊
    let (d,n,m) := u
    0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧ ∀ r : ℕ, ∀ σ : ℝ, 0≤σ →
      ∀ (t : Fin r → ℝ) (w : ℕ→ℕ→ℝ), (∀ p q,|w p q|≤1) → ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
        (∑ i,∑ j,‖edgeMatrix N D σ t w v i j‖^2) ≤
          directEdgeCorrelation N D σ t w T γ d n m+64*(r:ℝ)^2
  let f (N : ℕ) := Classical.epsilon (P N)
  refine ⟨f,edge_correlation_bound_suffices (@directEdgeCorrelation) hδ hρ hρ' hD K hK f ?_⟩
  filter_upwards [hs] with N hs
  intro he L T
  obtain ⟨d,n,m,hd,hn,hwide,hm⟩ := hs he
  have hex : ∃ u,P N u := ⟨(d,n,m),hd,hn,hwide,hm⟩
  have hchosen : P N (f N) := Classical.epsilon_spec hex
  rcases hx : f N with ⟨d',n',m'⟩
  rw [hx] at hchosen
  obtain ⟨hd',hn',hmd',hb⟩ := hchosen
  exact ⟨hd',hn',hmd',fun r _ => hb r⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.direct_edge_bound_suffices

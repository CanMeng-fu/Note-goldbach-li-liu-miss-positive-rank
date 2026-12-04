import RemoteEdgeMatrixSample
import RemoteUnbalancedWindowGeometry

noncomputable section
open Filter MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

abbrev EdgeCorrelationValue := {r : ℕ} → ℕ → ℝ → ℝ → (Fin r → ℝ) → (ℕ → ℕ → ℝ) → ℕ → ℝ → ℝ → ℕ → ℕ → ℝ

def EdgeCorrelationBound (G : EdgeCorrelationValue) (δ ρ γ D c h : ℝ) (f : ℕ → ℝ×ℕ×ℕ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  let T := ⌊(N:ℝ)/L^16⌋₊
  let (d,n,m) := f N
  G N D (c/L) (fun i : Fin r => gridHeight c L i)
    (largeShiftWindowWeight N δ ρ h) T γ d n m ≤
      (modelGain c/512)^2/128*(r:ℝ)*L^4

def EdgeDeterminantBound (δ ρ γ D c h : ℝ) (f : ℕ → ℝ×ℕ×ℕ) (N k : ℕ) : Prop :=
  EdgeCorrelationBound (@probeCorrelation) δ ρ γ D c h f N k

/-- A common-height estimate of the matrix energy turns a scalar correlation
bound into the positive index required by the frozen statement. -/
theorem edge_correlation_bound_suffices (G : EdgeCorrelationValue) {δ ρ γ D : ℝ}
    (hδ : 0<δ) (hρ : 0<ρ) (hρ' : ρ<1) (hD : 4<D)
    (K : ℝ) (hK : 0 < K) (f : ℕ → ℝ×ℕ×ℕ)
    (hs : ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let T := ⌊(N:ℝ)/L^16⌋₊
      let (d,n,m) := f N
      0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧ ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ →
      ∀ (t : Fin r → ℝ) (w : ℕ → ℕ → ℝ), (∀ p q, |w p q|≤1) → ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
        (∑ i,∑ j,‖edgeMatrix N D σ t w v i j‖^2) ≤ G N D σ t w T γ d n m+64*(r:ℝ)^2) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          EdgeCorrelationBound G δ ρ γ D c h f N k) → Goal) := by
  filter_upwards [large_shift_floor_suffices hδ hρ hρ' hD hK.le] with c hcrit
  obtain ⟨hc,h,hh,hcrit⟩ := hcrit
  refine ⟨hc,h,hh,fun hrest => hcrit ?_⟩
  let g := modelGain c/512
  let b := g^2/128
  have hc' := zero_lt_one.trans hc
  have hg : 0<g := div_pos (modelGain_pos hc') (by norm_num)
  have hb : 0<b := by dsimp only [b]; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hrest,hs,eventually_twice_frozen_rank_le,hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop (128/b)] with N hrest hs hr hL1 hscale
  intro inst he hN hgrh k hm
  let L := Real.log N
  let r := 2*k
  let w := largeShiftWindowWeight N δ ρ h
  let t (i : Fin r) := gridHeight c L i
  let T := ⌊(N:ℝ)/L^16⌋₊
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hr' : (r:ℝ)≤2*L^2 := hr
  rcases hmesh : f N with ⟨d,n,m⟩
  have hs' := hs he
  rw [hmesh] at hs'
  obtain ⟨_,_,_,hs'⟩ := hs'
  obtain ⟨v,hv,hv',hmat⟩ := hs' r hr' (c/L) (div_nonneg hc'.le hL.le) t w
    (largeShiftWindowWeight_abs_le hL1 hδ hρ.le h)
  have hrem := hrest inst he hN hgrh hm
  change EdgeCorrelationBound G δ ρ γ D c h f N k at hrem
  simp only [EdgeCorrelationBound,hmesh] at hrem
  change G N D (c/L) t w T γ d n m ≤ b*(r:ℝ)*L^4 at hrem
  let A := edgeMatrix N D (c/L) t w v
  let τ := g*L^2
  have hτ : 0<τ := mul_pos hg (sq_pos_of_pos hL)
  obtain ⟨V,hcod,hV⟩ := frobenius_subspace A hτ
  have hsmall : 64*(r:ℝ)^2 ≤ b*(r:ℝ)*L^4 := by
    change 128/b≤L at hscale
    have hbudget : 128 ≤ b*L^2 := ((div_le_iff₀ hb).mp hscale).trans
      (by linarith only [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hL.le (show 1≤L from hL1)) hb.le])
    have hu : 64*(r:ℝ)≤b*L^4 := by
      linarith only [mul_le_mul_of_nonneg_left hr' (by norm_num : 0≤(64:ℝ)),
        mul_le_mul_of_nonneg_right hbudget (sq_nonneg L)]
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) r)]
  refine ⟨v,by rwa [abs_of_nonneg hv],V,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hτ)).mp
    apply (hcod.trans hmat).trans ((add_le_add hrem hsmall).trans_eq ?_)
    dsimp only [b,τ]; ring
  · intro z hz
    have hh := (abs_le.mp (hV z hz)).1
    change -g*L^2*‖z‖^2 ≤ weightedPrimeOff N D (fun i => line (c/L) (t i+v)) z w
    rw [←offHeightSum_re,off_height_sum_matrix]
    simpa only [edgeMatrixForm,A,τ,neg_mul] using hh

/-- A single signed scalar estimate on the retained correlations of the actual
prime pairs suffices for all k at the original threshold. The mesh is chosen
before c, h and the arithmetic hypothesis on N. -/
theorem edge_determinant_bound_suffices {δ ρ γ D : ℝ} (hδ : 0<δ) (hρ : 0<ρ) (hρ' : ρ<1)
    (hγ : 0<γ) (hD : 4<D) :
    ∃ f : ℕ → ℝ×ℕ×ℕ, ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          EdgeDeterminantBound δ ρ γ D c h f N k) → Goal) := by
  obtain ⟨K,hK,f,hs⟩ := eventually_actual_edge_matrix (show 1≤D by linarith) hγ
  exact ⟨f,edge_correlation_bound_suffices (@probeCorrelation) hδ hρ hρ' hD K hK f hs⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.edge_correlation_bound_suffices
#print axioms LiLiuRemoteSelberg.edge_determinant_bound_suffices

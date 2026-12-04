import SelectedMirrorRank
import ScaledHalfBudget

namespace LiLiuSelectedMirror

open Filter MeasureTheory LiLiuPositiveRank LiLiuMirrorPairTrace ConditionalGoldbach

def FullRankAtMultiplier (C : ℝ) : Prop :=
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := LiLiuPositiveRank.singularSeries N
      let H := Lp ℂ 2 (hardyMeasure N)
      Even N → Real.exp 10 < (N:ℝ) → frozenLocalGRH N →
      trueCentralMass N ≤ (∫ v : ℝ, mirrorProfile v^2)*σ/(32*k) →
      ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
        frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
        Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j : ℂ) • basis j) ∧
        ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, C*σ / budget k < μ (ix i)

noncomputable def energyConstant : ℝ := Real.exp 2/(2*Real.pi)

noncomputable def energySlope : ℝ :=
  energyConstant*256*(∫ v : ℝ, deriv mirrorProfile v^2)/(∫ v : ℝ, mirrorProfile v^2)

theorem energyConstant_pos : 0 < energyConstant := by unfold energyConstant; positivity

theorem energySlope_pos : 0 < energySlope :=
  div_pos (mul_pos (mul_pos energyConstant_pos (by norm_num)) mirror_energy_pos) mirror_mass_pos

theorem frozen_budget_eq (j : ℕ) : budget j = energyConstant+energySlope*(j:ℝ)^2 := by
  dsimp [budget,energyConstant,energySlope]
  ring

theorem full_rank_of_energy_bound {C E L : ℝ} (hc : 0 < C) (Epos : 0 < E) (Lpos : 0 < L)
    (gap : C*L < 4*energySlope)
    (normInput : ∀ {N r : ℕ}, 1 < N → 0 < r → ∀ x : Fin (2*r) → ℝ,
      (∑ i, x i^2) = 1 → physicalEnergy N (mirrorTest r x) ≤ E+L*(r:ℝ)^2) :
    FullRankAtMultiplier C := by
  let a := energyConstant
  let b := energySlope
  have ap : 0 < a := energyConstant_pos
  have bp : 0 < b := energySlope_pos
  obtain ⟨s,hs,K,hK⟩ := (show ∃ s : ℕ, 2 ≤ s ∧ ∃ K : ℕ, ∀ j ≥ K,
    s ≤ j ∧ C*(E+L*((((j+s+1)/2:ℕ):ℝ))^2) < (1-1/(s:ℝ))*(a+b*(j:ℝ)^2) from by
      obtain ⟨s,hs,h⟩ := eventually_scaled_half_energy_lt Epos ap Lpos bp hc gap
      exact ⟨s,hs,Filter.eventually_atTop.mp h⟩)
  have hlog : Tendsto (fun N : ℕ => ⌊(Real.log N)^2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [hlog.eventually_ge_atTop K, eventually_loss_trace] with N nk loss
  intro instN k σ H he hl hg hm
  obtain ⟨sk,scalar⟩ := hK k (nk.trans (le_max_right ..))
  let r := (k+s+1)/2
  let D := E+L*(r:ℝ)^2
  have dp : 0 < D := by dsimp [D]; positivity
  change C*D < (1-1/(s:ℝ))*(a+b*(k:ℝ)^2) at scalar
  change C*D < (1-1/(s:ℝ))*(energyConstant+energySlope*(k:ℝ)^2) at scalar
  rw [← frozen_budget_eq] at scalar
  obtain ⟨σ₀,p₀,lb⟩ := frozen_product_and_floor.2
  have hp : 0 < σ := p₀.trans_le (lb N)
  have cmp : C*σ/budget k < (1-1/(s:ℝ))*σ/D := by
    apply (div_lt_div_iff₀ (budget_pos k) dp).mpr
    convert mul_lt_mul_of_pos_right scalar hp using 1 <;> ring
  obtain ⟨hb,_,ha⟩ := large_parameters hl
  let T := residualOperator ha N
  obtain ⟨_,_,comp,adj,_,⟨sp⟩,_⟩ := proposition_5_3 N he hl hg ha
  have realizes := LiLiuHardyBridge.realizes_of_upstream_pairing N (by omega) hg T
    (proposition_5_4_kernel_pairing N he hl hg ha)
  obtain ⟨ix,inj,pos⟩ := full_rank_at_spare_scale hs sk he hl hg ha (loss hm) dp (normInput (by omega) (by change 0 < (k+s+1)/2; omega : 0 < r))
    sp.basis sp.values sp.diagonal sp.squareSummable
  exact ⟨sp.basis,sp.values,T,realizes,comp,adj,sp.squareSummable,sp.diagonal,ix,inj,
    fun i => cmp.trans (pos i)⟩
end LiLiuSelectedMirror

#print axioms LiLiuSelectedMirror.full_rank_of_energy_bound

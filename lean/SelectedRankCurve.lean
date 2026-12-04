import SelectedMirrorSpectrum

namespace LiLiuSelectedMirror

open Filter MeasureTheory LiLiuPositiveRank LiLiuMirrorPairTrace ConditionalGoldbach

/-- All intermediate ranks occur in a single actual eigenbasis. The estimates at m
use the loss budget of the original k in the hypothesis. -/
theorem selected_rank_curve :
    ∃ m₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := LiLiuPositiveRank.singularSeries N
      let H := Lp ℂ 2 (hardyMeasure N)
      Even N → Real.exp 10 < (N:ℝ) → frozenLocalGRH N →
      trueCentralMass N ≤ (∫ v : ℝ, mirrorProfile v^2)*σ/(32*k) →
      ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
        frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
        Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j : ℂ) • basis j) ∧
        ∀ m : ℕ, m₀ ≤ m → m ≤ k →
          ∃ ix : Fin m → ℕ, Function.Injective ix ∧ ∀ i, 15*σ / budget m < μ (ix i) := by
  let ε := (1:ℝ)/512
  let E := energyConstant*((1+ε⁻¹)/4)
  let L := (1+ε)*(17/64)*energySlope
  have ap := energyConstant_pos
  have bp := energySlope_pos
  have ep : 0 < ε := by norm_num [ε]
  have Epos : 0 < E := by dsimp [E]; positivity
  have Lpos : 0 < L := by dsimp [L]; positivity
  have gap : 15*L < 4*energySlope := by dsimp [L,ε]; linarith only [bp]
  obtain ⟨s,hs,hscalar⟩ :=
    eventually_scaled_half_energy_lt Epos ap Lpos bp (by norm_num : (0:ℝ)<15) gap
  obtain ⟨M, hM⟩ := eventually_atTop.mp hscalar
  refine ⟨M, ?_⟩
  filter_upwards [eventually_loss_trace] with N loss
  intro instN k σ H he hl hg hm
  obtain ⟨hbig,_,ha⟩ := large_parameters hl
  let T := residualOperator ha N
  obtain ⟨_,_,comp,adj,_,⟨sp⟩,_⟩ := proposition_5_3 N he hl hg ha
  have realizes := LiLiuHardyBridge.realizes_of_upstream_pairing N (by omega) hg T
    (proposition_5_4_kernel_pairing N he hl hg ha)
  refine ⟨sp.basis,sp.values,T,realizes,comp,adj,sp.squareSummable,sp.diagonal,?_⟩
  intro m hmM hmk
  obtain ⟨hsm,scalar⟩ := hM m hmM
  let r := (m+s+1)/2
  have rpos : 0 < r := by dsimp [r]; omega
  let D := E+L*(r:ℝ)^2
  have dpos : 0 < D := by dsimp [D]; positivity
  obtain ⟨σ₀,hσ,lb⟩ := frozen_product_and_floor.2
  have σpos : 0 < σ := hσ.trans_le (lb N)
  have nm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have mk : (m:ℝ) ≤ k := by exact_mod_cast hmk
  have trace (j : ℕ) (hj : 0 < j) : ∑ i, pairLoss N j i ≤ (j:ℝ)*σ/(2*m) := by
    apply (loss hm j hj).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have energy (x : Fin (2*r) → ℝ) (hx : (∑ i, x i^2)=1) :
      physicalEnergy N (mirrorTest r x) ≤ D := by
    apply (mirrorTest_physicalEnergy_young (by omega) rpos x hx ep).trans_eq
    dsimp [D,E,L,energyConstant,energySlope]
    ring
  have cmp : 15*σ/budget m < (1-1/(s:ℝ))*σ/D := by
    change 15*D < (1-1/(s:ℝ))*(energyConstant+energySlope*(m:ℝ)^2) at scalar
    rw [← frozen_budget_eq] at scalar
    apply (div_lt_div_iff₀ (budget_pos m) dpos).mpr
    convert mul_lt_mul_of_pos_right scalar σpos using 1 <;> ring
  obtain ⟨ix,hinj,hpos⟩ := full_rank_at_spare_scale hs hsm he hl hg ha trace dpos energy
    sp.basis sp.values sp.diagonal sp.squareSummable
  exact ⟨ix,hinj, fun i => cmp.trans (hpos i)⟩

/-- This test compares an intermediate rank directly to the exact original threshold. -/
theorem cutoff_of_curve {m k : ℕ} {σ : ℝ} (hp : 0 < σ)
    (h : budget m ≤ 60 * Real.sqrt (budget k)) :
    σ/(4*Real.sqrt (budget k)) ≤ 15*σ/budget m := by
  have hs := Real.sqrt_pos.mpr (budget_pos k)
  apply (div_le_div_iff₀ (by positivity) (budget_pos m)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h hp.le]

/-- Every coefficient gamma strictly within this explicit range works in the original
threshold count for all sufficiently large k. -/
theorem floor_rank_in_curve {γ : ℝ} (hp : 0 < γ)
    (hγ : energySlope*γ^2 < 60*Real.sqrt energySlope) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, let m := ⌊γ*Real.sqrt (k:ℝ)⌋₊
      M ≤ m ∧ m ≤ k ∧ budget m ≤ 60*Real.sqrt (budget k) := by
  let b := energySlope
  let a := energyConstant
  have bp : 0 < b := energySlope_pos
  have ap : 0 < a := energyConstant_pos
  have dpos : 0 < 60*Real.sqrt b-b*γ^2 := by linarith only [hγ]
  have hk := tendsto_natCast_atTop_atTop (R := ℝ)
  have hroot := Real.tendsto_sqrt_atTop.comp hk
  have hm := tendsto_nat_floor_atTop.comp (hroot.const_mul_atTop hp)
  filter_upwards [hm.eventually_ge_atTop M, hroot.eventually_ge_atTop γ,
    hk.eventually_ge_atTop (a/(60*Real.sqrt b-b*γ^2))] with k km kg ka
  intro m
  change M ≤ m at km
  change γ ≤ Real.sqrt (k : ℝ) at kg
  change a/(60*Real.sqrt b-b*γ^2) ≤ (k:ℝ) at ka
  have fm : (m:ℝ) ≤ γ*Real.sqrt (k:ℝ) := Nat.floor_le (by positivity)
  have sk := Real.sq_sqrt (Nat.cast_nonneg k : 0 ≤ (k:ℝ))
  have kg' := mul_le_mul_of_nonneg_right kg (Real.sqrt_nonneg (k:ℝ))
  have mk : (m:ℝ) ≤ k := fm.trans (by nlinarith only [kg', sk])
  refine ⟨km, by exact_mod_cast mk, ?_⟩
  have f2 := pow_le_pow_left₀ (Nat.cast_nonneg m) fm 2
  rw [mul_pow, sk] at f2
  have root : Real.sqrt b * (k:ℝ) ≤ Real.sqrt (budget k) := by
    calc
      _ = Real.sqrt (b*(k:ℝ)^2) := by rw [Real.sqrt_mul bp.le, Real.sqrt_sq (Nat.cast_nonneg k)]
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [frozen_budget_eq]; exact le_add_of_nonneg_left ap.le)
  rw [frozen_budget_eq]
  change a+b*(m:ℝ)^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left f2 bp.le, (div_le_iff₀ dpos).1 ka, root]

theorem original_threshold_at_explicit_rank {γ : ℝ} (hp : 0 < γ)
    (hγ : energySlope*γ^2 < 60*Real.sqrt energySlope) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := LiLiuPositiveRank.singularSeries N
      let H := Lp ℂ 2 (hardyMeasure N)
      Even N → Real.exp 10 < (N:ℝ) → frozenLocalGRH N →
      trueCentralMass N ≤ (∫ v : ℝ, mirrorProfile v^2)*σ/(32*k) →
      ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
        frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
        Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j : ℂ) • basis j) ∧
        ∃ ix : Fin ⌊γ*Real.sqrt (k:ℝ)⌋₊ → ℕ, Function.Injective ix ∧
          ∀ i, σ/(4*Real.sqrt (budget k)) < μ (ix i) := by
  obtain ⟨M,curve⟩ := selected_rank_curve
  have hlog : Tendsto (fun N : ℕ => ⌊(Real.log N)^2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (floor_rank_in_curve hp hγ M)
  filter_upwards [curve,hlog.eventually_ge_atTop K] with N hN hlarge
  intro inst k σ H he hl hg hm
  obtain ⟨b,μ,T,actual,hc,hsa,hs,heig,hcurve⟩ := hN he hl hg hm
  obtain ⟨hmM,hmk,hcomp⟩ := hK k (hlarge.trans (le_max_right ..))
  obtain ⟨ix,hinj,hpos⟩ := hcurve _ hmM hmk
  obtain ⟨_,h₀,lb⟩ := frozen_product_and_floor.2
  have cmp := cutoff_of_curve (h₀.trans_le (lb N)) hcomp
  exact ⟨b,μ,T,actual,hc,hsa,hs,heig,ix,hinj,fun i => cmp.trans_lt (hpos i)⟩

end LiLiuSelectedMirror

#print axioms LiLiuSelectedMirror.selected_rank_curve
#print axioms LiLiuSelectedMirror.cutoff_of_curve
#print axioms LiLiuSelectedMirror.floor_rank_in_curve
#print axioms LiLiuSelectedMirror.original_threshold_at_explicit_rank

import FrozenFactorImbalanceRank
import RemoteRoughScreen

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

def TransferredFloor (form : {r : ℕ} → (Fin r→ℝ) → EuclideanSpace ℂ (Fin r) → ℝ) (c K : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/256 ∧ ∀ z ∈ V,
      -(modelGain c/8192)*L^2*‖z‖^2 ≤ form (fun j : Fin r => gridHeight c L j+v) z

theorem transferred_floor_suffices {δ ρ D K : ℝ} (hδ : 0<δ)
    (hhalf : (1:ℝ)/2≤ρ) (hρ' : ρ<3/2) (hD : 4<D) (hK : 0≤K)
    (form : (N : ℕ) → (h c : ℝ) → {r : ℕ} → (Fin r→ℝ) → EuclideanSpace ℂ (Fin r) → ℝ)
    (htransfer : ∀ {H h c a : ℝ}, 0≤H → 0<h → 0<c → 0<a → ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ j, |t j|≤H*L) → ∀ z : EuclideanSpace ℂ (Fin r),
      |weightedPrimeOff N D (fun j => line (c/L) (t j)) z (largeShiftWindowWeight N δ ρ h)-form N h c t z|≤a*‖z‖^2) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          TransferredFloor (fun t z => form N h c t z) c K N k) → Goal) := by
  have hρ : 0<ρ := (by norm_num : (0:ℝ)<1/2).trans_le hhalf
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [factor_imbalance_floor_suffices hδ hhalf hρ' hD hK] with c hcrit
  obtain ⟨hc,h,hh,hcrit⟩ := hcrit
  have hc' : 0<c := by linarith
  let H := 4*Real.pi*c+K
  have hH : 0≤H := by dsimp only [H]; positivity
  let a := modelGain c/16384
  have ha : 0<a := div_pos (modelGain_pos hc') (by norm_num)
  refine ⟨hc,h,hh,fun ham => hcrit ?_⟩
  filter_upwards [ham,eventually_factor_imbalance_transfer (show 1≤D by linarith) hH hδ hρ hh hc' ha,
    htransfer hH hh hc' ha,eventually_twice_frozen_rank_le,hlog.eventually_ge_atTop 1]
    with N ham hfactor hscreen hr hL1
  intro inst he hN hgrh k hm
  let L := Real.log N
  let r := 2*k
  have hL : 0<L := zero_lt_one.trans_le hL1
  obtain ⟨v,hv,V,hdV,hV⟩ := ham inst he hN hgrh hm
  refine ⟨v,hv,V,hdV,?_⟩
  intro z hz
  let t (j : Fin r) := gridHeight c L j+v
  have ht := shift_height_bound hc' hL hr hv
  have h₁ := (abs_le.mp (hfactor r hr t ht z)).2
  have h₂ := (abs_le.mp (hscreen r hr t ht z)).1
  have h₃ := hV z hz
  change -(modelGain c/8192)*L^2*‖z‖^2 ≤ form N h c t z at h₃
  change -(modelGain c/4096)*L^2*‖z‖^2≤factorImbalanceForm N D δ ρ h c t z
  have hbudget := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1≤L from hL1) (n:=2)) (mul_nonneg ha.le (sq_nonneg ‖z‖))
  dsimp only [a] at h₁ h₂ hbudget
  linarith only [h₁,h₂,h₃,hbudget]

def RoughFactorFloor (δ ρ c K D h : ℝ) (N k : ℕ) : Prop :=
  TransferredFloor (fun t z => screenedFactorForm N D δ ρ h c (fun _ => roughScreen N h) t z) c K N k

/-- With the original two-long-prime term retained, every short endpoint
coefficient may be restricted both to rough numbers and to factorizations
with two power-sized factors before testing the frozen rank. -/
theorem rough_factor_floor_suffices {δ ρ D K : ℝ} (hδ : 0<δ)
    (hhalf : (1:ℝ)/2≤ρ) (hρ' : ρ<3/2) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          RoughFactorFloor δ ρ c K D h N k) → Goal) := by
  apply transferred_floor_suffices hδ hhalf hρ' hD hK
    (fun N h c {_r} t z => screenedFactorForm N D δ ρ h c (fun _ => roughScreen N h) t z)
  intro H h c a hH hh hc ha
  have hρ : 0<ρ := (by norm_num : (0:ℝ)<1/2).trans_le hhalf
  filter_upwards [eventually_screened_imbalance_transfer (show 1≤D by linarith) hH hδ hρ hh hc ha,
    eventually_rough_screen_fits hh] with N hcomp hfit
  exact hcomp _ hfit

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.transferred_floor_suffices
#print axioms LiLiuRemoteSelberg.rough_factor_floor_suffices

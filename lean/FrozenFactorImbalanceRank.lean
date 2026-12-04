import RemoteFactorImbalance
import FrozenExtendedProductRank

noncomputable section
open Filter MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

def FactorImbalanceFloor (δ ρ c K D h : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/256 ∧ ∀ z ∈ V,
      -(modelGain c/4096)*L^2*‖z‖^2 ≤
        factorImbalanceForm N D δ ρ h c (fun j : Fin r => gridHeight c L j+v) z

/-- The frozen full rank follows from the long block and the signed short-leg residual supported on factorizable endpoints, at the improved product cutoff. -/
theorem factor_imbalance_floor_suffices {δ ρ D K : ℝ} (hδ : 0<δ)
    (hhalf : (1:ℝ)/2≤ρ) (hρ' : ρ<3/2) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          FactorImbalanceFloor δ ρ c K D h N k) → Goal) := by
  have hρ : 0<ρ := (by norm_num : (0:ℝ)<1/2).trans_le hhalf
  have heq {N : ℕ} (hL : 1≤Real.log N) (x : ℝ) (p q : ℕ) :
      extendedShiftWeight N δ ρ x p q=largeShiftWindowWeight N δ ρ x p q := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hL hhalf
    have hs : sievedProductCutoff N (1/2) ≤ sievedProductCutoff N ρ :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hL) _))
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α:=ℝ) N)) 2
    unfold extendedShiftWeight largeShiftWindowWeight sievedProductWeight
    by_cases hp : (p:ℝ)*q ≤ sievedProductCutoff N ρ
    · simp [hp]
    · have hlow : ¬(p:ℝ)*q ≤ sievedProductCutoff N (1/2) := fun hh => hp (hh.trans hs)
      simp only [ite_eq_right hp,ite_eq_right hlow]
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [extended_product_window_suffices hδ hρ hρ' hD hK] with c hcrit
  obtain ⟨hc,h,hh,hcrit⟩ := hcrit
  have hc' : 0<c := by linarith
  have hg := modelGain_pos hc'
  let H := 4*Real.pi*c+K
  have hH : 0≤H := by dsimp only [H]; positivity
  let a := modelGain c/4096
  have ha : 0<a := by dsimp only [a]; positivity
  refine ⟨hc,h,hh,fun ham => hcrit ?_⟩
  filter_upwards [ham,eventually_factor_imbalance_transfer (show 1≤D by linarith) hH hδ hρ hh hc' ha,
    eventually_twice_frozen_rank_le,hlog.eventually_ge_atTop 1] with N ham hcomp hr hL1
  intro inst he hN hgrh k hm
  let L := Real.log N
  let r := 2*k
  have hL : 0<L := zero_lt_one.trans_le hL1
  obtain ⟨v,hv,V,hdV,hV⟩ := ham inst he hN hgrh hm
  refine ⟨v,hv,V,hdV,?_⟩
  intro z hz
  let t (j : Fin r) := gridHeight c L j+v
  let s (j : Fin r) := shiftPoint c L v j
  have hdiff := (abs_le.mp (hcomp r hr t (shift_height_bound hc' hL hr hv) z)).1
  change -(a*‖z‖^2) ≤ weightedPrimeOff N D s z (largeShiftWindowWeight N δ ρ h) -
    factorImbalanceForm N D δ ρ h c t z at hdiff
  have hmain := hV z hz
  change -a*L^2*‖z‖^2 ≤ factorImbalanceForm N D δ ρ h c t z at hmain
  change -(modelGain c/2048)*L^2*‖z‖^2 ≤ weightedPrimeOff N D s z (extendedShiftWeight N δ ρ h)
  rw [show extendedShiftWeight N δ ρ h = largeShiftWindowWeight N δ ρ h from funext (fun p => funext (heq hL1 h p))]
  have hbudget := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1≤L from hL1) (n:=2))
    (mul_nonneg ha.le (sq_nonneg ‖z‖))
  dsimp only [a] at hmain hdiff hbudget
  linarith only [hmain,hdiff,hbudget]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.factor_imbalance_floor_suffices

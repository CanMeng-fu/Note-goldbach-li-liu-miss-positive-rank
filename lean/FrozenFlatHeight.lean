import FrozenFlatFullRank
import MirrorFrozenSepticEnergy

noncomputable section
open MeasureTheory Filter LiLiuPositiveRank LiLiuSelectedMirror
namespace LiLiuFlatMirror

/-- The actual pointwise height of the flat cells reduces the central loss by sixteen. -/
theorem full_rank_of_pointwise_price {a : ℝ} (ha : 0 < a)
    (hprice : ∀ k : ℕ, 100000 ≤ k →
      a*energyConstant*(3/4+68*((((k+1)/2 : ℕ):ℝ))^2*(1000/99)) ≤ (999/1000)*budget k) :
    FullRankAtMultiplier a := by
  have hlog : Tendsto (fun N : ℕ => ⌊(Real.log N)^2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [hlog.eventually_ge_atTop 100000,eventually_centralMangoldtMass] with N hNk hc
  intro instN k σ H he hl hg hm
  have hk : 100000 ≤ k := hNk.trans (le_max_right ..)
  let r := (k+1)/2
  let t := a*σ/budget k
  have hr : 0 < r := by dsimp [r]; omega
  have hdim : k ≤ 2*r := by dsimp [r]; omega
  have hR : (r:ℝ) ≤ (501/1000:ℝ)*k := half_rank_le (by omega)
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨_,h₀,hfloor⟩ := frozen_product_and_floor.2
  have hσ : 0 < σ := h₀.trans_le (hfloor N)
  have hU := budget_pos k
  have ht : 0 < t := by dsimp [t]; positivity
  apply rank_from_flat_loss_budgets he hl hg hr hdim ht (a:=999/1000) (b:=1/1800) (by norm_num)
  · have hp := mul_le_mul_of_nonneg_right (hprice k hk) (div_nonneg hσ.le hU.le)
    calc
      _ = (a*(energyConstant*(3/4+68*(r:ℝ)^2*(1000/99)))) * (σ/budget k) := by dsimp [t]; ring
      _ ≤ ((999/1000)*budget k)*(σ/budget k) := by simpa only [mul_assoc,r] using hp
      _ = (999/1000)*σ := by field_simp [hU.ne']
  · have hA := mul_le_mul_of_nonneg_left frozen_mirror_mass_upper (Nat.cast_nonneg r)
    have hP : 33/1000 ≤ flatMass := profile_mass_lower
    have hcmp : (r:ℝ)*(∫ u : ℝ, mirrorProfile u^2)*60 ≤ flatMass*k :=
      by nlinarith only [hA,hR,mul_le_mul_of_nonneg_right hP hkR.le]
    have hnum : (∫ u : ℝ, mirrorProfile u^2)/(16*k) /16 ≤ unitMass r/1800 := by
      change _ ≤ (2*(1/(16*(r:ℝ)))*flatMass)/1800
      field_simp
      nlinarith only [hcmp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) mirror_mass_pos.le]
    calc
      _ ≤ _ := div_le_div_of_nonneg_right (hc hm) (by norm_num : (0:ℝ)≤16)
      _ = (((∫ u : ℝ, mirrorProfile u^2)/(16*(k:ℝ)))/16)*σ := by ring
      _ ≤ (unitMass r/1800)*σ := mul_le_mul_of_nonneg_right hnum hσ.le
      _ = _ := by ring

/-- All k actual eigenvalue indices at (67/2) times sigma/U(k). -/
theorem full_rank_sixty_seven_halves : FullRankAtMultiplier (67/2) := by
  apply full_rank_of_pointwise_price (by norm_num)
  intro k hk
  have hs : 5760*energyConstant ≤ energySlope := by
    unfold energySlope
    apply (le_div_iff₀ mirror_mass_pos).mpr
    have h := mul_le_mul_of_nonneg_left mirror_profile_septic_energy_lower
      (mul_nonneg energyConstant_pos.le (by norm_num : (0:ℝ) ≤ 256))
    linarith only [h]
  have hkR : (100000:ℝ) ≤ k := by exact_mod_cast hk
  have hhalf : 2*((((k+1)/2:ℕ):ℝ)) ≤ (k:ℝ)+1 := by
    exact_mod_cast (show 2*((k+1)/2) ≤ k+1 by omega)
  have hr : (((k+1)/2:ℕ):ℝ) ≤ (50001/100000:ℝ)*k := by linarith only [hkR,hhalf]
  have hr2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
  have hk2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100000) hkR 2
  have hp : (67/2:ℝ)*(3/4+68*((((k+1)/2:ℕ):ℝ))^2*(1000/99)) ≤
       (999/1000)*(1+5760*(k:ℝ)^2) := by nlinarith only [hr2,hk2]
  rw [frozen_budget_eq]
  have h := mul_le_mul_of_nonneg_left hp energyConstant_pos.le
  have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (k:ℝ))
  linarith only [h,hh]

end LiLiuFlatMirror
#print axioms LiLiuFlatMirror.full_rank_of_pointwise_price
#print axioms LiLiuFlatMirror.full_rank_sixty_seven_halves

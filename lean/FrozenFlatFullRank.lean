import FrozenFlatRank
import FlatMirrorFullPrice

noncomputable section
open LiLiuPositiveRank LiLiuSelectedMirror MeasureTheory Filter
namespace LiLiuFlatMirror

/-- A uniform energy budget for the half-size mirror family gives all k indices. -/
theorem full_rank_of_half_price {a : ℝ} (ha : 0 < a)
    (hprice : ∀ k : ℕ, 1000 ≤ k →
      a*energyConstant*(3/4+68*((((k+1)/2 : ℕ):ℝ))^2*(1000/99)) ≤ (99/100)*budget k) :
    FullRankAtMultiplier a := by
  have hlog : Tendsto (fun N : ℕ => ⌊(Real.log N)^2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [hlog.eventually_ge_atTop 1000,eventually_centralMangoldtMass] with N hNk hc
  intro instN k σ H he hl hg hm
  have hk : 1000 ≤ k := hNk.trans (le_max_right ..)
  let r := (k+1)/2
  let t := a*σ/budget k
  have hr : 0 < r := by dsimp [r]; omega
  have hdim : k ≤ 2*r := by dsimp [r]; omega
  have hR : (r:ℝ) ≤ (501/1000:ℝ)*k := half_rank_le hk
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨_,h₀,hfloor⟩ := frozen_product_and_floor.2
  have hσ : 0 < σ := h₀.trans_le (hfloor N)
  have hU := budget_pos k
  have ht : 0 < t := by dsimp [t]; positivity
  apply rank_from_flat_budgets he hl hg hr hdim ht (a:=99/100) (b:=1/120) (by norm_num)
  · have hp := mul_le_mul_of_nonneg_right (hprice k hk) (div_nonneg hσ.le hU.le)
    calc
      _ = (a*(energyConstant*(3/4+68*(r:ℝ)^2*(1000/99)))) * (σ/budget k) := by dsimp [t]; ring
      _ ≤ ((99/100)*budget k)*(σ/budget k) := by simpa only [mul_assoc,r] using hp
      _ = (99/100)*σ := by field_simp [hU.ne']
  · have hA := mul_le_mul_of_nonneg_left frozen_mirror_mass_upper (Nat.cast_nonneg r)
    have hP : 33/1000 ≤ flatMass := profile_mass_lower
    have hcmp : (r:ℝ)*(∫ u : ℝ, mirrorProfile u^2)*60 ≤ flatMass*k :=
      by nlinarith only [hA,hR,mul_le_mul_of_nonneg_right hP hkR.le]
    have hnum : (∫ u : ℝ, mirrorProfile u^2)/(16*k) ≤ unitMass r/120 := by
      change _ ≤ (2*(1/(16*(r:ℝ)))*flatMass)/120
      field_simp
      linarith only [hcmp]
    calc
      _ ≤ _ := hc hm
      _ = ((∫ u : ℝ, mirrorProfile u^2)/(16*(k:ℝ)))*σ := by ring
      _ ≤ (unitMass r/120)*σ := mul_le_mul_of_nonneg_right hnum hσ.le
      _ = _ := by ring

theorem full_rank_of_price {a : ℝ} (ha : 0 < a)
    (hprice : ∀ k : ℕ, 1000 ≤ k →
      a*energyConstant*(3/4+68*((((k+1)/2 : ℕ):ℝ))^2*(1000/99)) ≤ (98/100)*budget k) :
    FullRankAtMultiplier a :=
  full_rank_of_half_price ha fun k hk => (hprice k hk).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (budget_pos k).le)

/-- All k indices at the threshold 23 σ/U(k). -/
theorem full_rank_twenty_three : FullRankAtMultiplier 23 :=
  full_rank_of_price (by norm_num) (fun _ hk => full_energy_price hk)

end LiLiuFlatMirror
#print axioms LiLiuFlatMirror.full_rank_of_price
#print axioms LiLiuFlatMirror.full_rank_twenty_three

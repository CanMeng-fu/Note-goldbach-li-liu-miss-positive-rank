import FlatMirrorFamily
import FlatMirrorPhysical
import FlatMirrorCutoff
import FrozenReduction

noncomputable section
open MeasureTheory Filter LiLiuPositiveRank LiLiuSelectedMirror
namespace LiLiuFlatMirror

theorem rank_from_flat_loss_budgets {N r m : ℕ} [NeZero N] (he : Even N)
    (hl : Real.exp 10 < (N:ℝ)) (hg : frozenLocalGRH N) (hr : 0 < r) (hm : m ≤ 2*r)
    {t a b : ℝ} (ht : 0 < t) (hgap : a+b<1)
    (hbudget : t*(energyConstant*(3/4+68*(r:ℝ)^2*(1000/99))) ≤ a*singularSeries N)
    (hsmall : centralMangoldtMass N/16 ≤ unitMass r*singularSeries N*b) :
    let H := Lp ℂ 2 (hardyMeasure N)
    ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
      frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
      Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j:ℂ) • basis j) ∧
      ∃ ix : Fin m → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  obtain ⟨_,h₀,hfloor⟩ := frozen_product_and_floor.2
  have hσ : 0 < singularSeries N := h₀.trans_le (hfloor N)
  have hN : 1 < N := by have h := (ConditionalGoldbach.large_parameters hl).1; omega
  have hp : 0 < flatMass := lt_of_lt_of_le (by norm_num : (0:ℝ)<33/1000) profile_mass_lower
  have hv : 0 < unitMass r := by unfold unitMass; positivity [mirrorWidth_pos hr]
  obtain ⟨basis,μ,T,realizes,hc,hsa,hs,heig,ix,inj,pos⟩ :=
    rank_of_symmetric_central_family he hl hg (flatFamily r) (fun x => (family_smooth x).of_le (by norm_num))
      (family_support hr) family_reflect ht (fun x hx => by
        have energy := mul_le_mul_of_nonneg_left (family_energy hN hr x hx) ht.le
        have cost : t*physicalEnergy N (flatFamily r x) ≤ unitMass r*(a*singularSeries N) :=
          energy.trans (by
            change t*(unitMass r * energyConstant * _) ≤ _
            rw [show t*(unitMass r*energyConstant*(3/4+68*(r:ℝ)^2*(1000/99))) =
                     unitMass r*(t*(energyConstant*(3/4+68*(r:ℝ)^2*(1000/99)))) by ring]
            exact mul_le_mul_of_nonneg_left hbudget hv.le)
        have loss := (family_loss_sixteenth hr x hx).trans hsmall
        rw [family_mass hr x hx]
        nlinarith only [cost,loss,mul_pos (mul_pos hv hσ) (sub_pos.mpr hgap)])
  exact ⟨basis,μ,T,realizes,hc,hsa,hs,heig,ix ∘ Fin.castLE hm,
    inj.comp (Fin.castLE_injective _),fun i => pos _⟩

theorem rank_from_flat_budgets {N r m : ℕ} [NeZero N] (he : Even N)
    (hl : Real.exp 10 < (N:ℝ)) (hg : frozenLocalGRH N) (hr : 0 < r) (hm : m ≤ 2*r)
    {t a b : ℝ} (ht : 0 < t) (hgap : a+b<1)
    (hbudget : t*(energyConstant*(3/4+68*(r:ℝ)^2*(1000/99))) ≤ a*singularSeries N)
    (hsmall : centralMangoldtMass N ≤ unitMass r*singularSeries N*b) :
    let H := Lp ℂ 2 (hardyMeasure N)
    ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
      frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
      Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j:ℂ) • basis j) ∧
      ∃ ix : Fin m → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  apply rank_from_flat_loss_budgets he hl hg hr hm ht hgap hbudget
  have hnn : 0≤centralMangoldtMass N := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  linarith only [hsmall,hnn]

/-- The central mass loss is negligible for any choice of at most √k mirrored cells. -/
private theorem eventual_flat_parameters (scale count : ℕ → ℕ)
    (hscale : ∀ᶠ k : ℕ in atTop, 0 < scale k ∧ count k ≤ 2*scale k ∧
      (scale k:ℝ) ≤ Real.sqrt k) :
    ∀ᶠ k : ℕ in atTop, let r := scale k
      10 ≤ k ∧ 0 < r ∧ count k ≤ 2*r ∧
      (∫ u : ℝ, mirrorProfile u ^ 2)/(16*k) ≤ unitMass r/2000 := by
  let A := ∫ u : ℝ, mirrorProfile u^2
  have hA : 0 < A := mirror_mass_pos
  have hP : 0 < flatMass := lt_of_lt_of_le (by norm_num : (0:ℝ)<33/1000) profile_mass_lower
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hroot.eventually_ge_atTop (1000*A/flatMass),
    eventually_ge_atTop (10:ℕ),hscale] with k hk hk10 hparam
  change 1000*A/flatMass ≤ Real.sqrt (k:ℝ) at hk
  let r := scale k
  obtain ⟨hr,hrank,hs⟩ := hparam
  refine ⟨hk10,hr,hrank,?_⟩
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hc : 1000*A ≤ flatMass*Real.sqrt k := by
    linarith only [(div_le_iff₀ hP).mp hk]
  have hprod : 1000*A*r ≤ flatMass*k := calc
    1000*A*r ≤ (1000*A)*Real.sqrt k := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (flatMass*Real.sqrt k)*Real.sqrt k := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  change A/(16*(k:ℝ)) ≤ (2*(1/(16*(r:ℝ)))*flatMass)/2000
  field_simp
  linarith only [hprod]

theorem frozen_rank_of_height_scale (scale count : ℕ → ℕ)
    (hscale : ∀ᶠ k : ℕ in atTop, 0 < scale k ∧ count k ≤ 2*scale k ∧
      (scale k:ℝ) ≤ Real.sqrt k)
    (hprice : ∀ {k : ℕ}, 10 ≤ k →
      energyConstant*(3/4+68*(scale k:ℝ)^2*(1000/99)) ≤ (9999/10000)*(4*Real.sqrt (budget k))) :
    LiLiuFrozenReduction.GoalAtRank count := by
  have hlog : Tendsto (fun N : ℕ => ⌊(Real.log N)^2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventual_flat_parameters scale count hscale)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    ((hlog.eventually_ge_atTop K).and eventually_centralMangoldtMass)
  refine ⟨frozen_product_and_floor.1,mirror_mass_pos,N₀,?_⟩
  intro N instN hn he hl hg hm
  let k := max 1 ⌊(Real.log N)^2⌋₊
  let r := scale k
  let σ := singularSeries N
  let t := σ/(4*Real.sqrt (budget k))
  obtain ⟨hk,hcentral⟩ := hN₀ N hn
  obtain ⟨hk10,hr,hrank,hsmall⟩ := hK k (hk.trans (le_max_right ..))
  have hmass := hcentral hm
  obtain ⟨_,h₀,hfloor⟩ := frozen_product_and_floor.2
  have hσ : 0 < σ := h₀.trans_le (hfloor N)
  have hU : 0 < 4*Real.sqrt (budget k) := by positivity [Real.sqrt_pos.mpr (budget_pos k)]
  have ht : 0 < t := div_pos hσ hU
  have hbudget : t * (energyConstant*(3/4+68*(r:ℝ)^2*(1000/99))) ≤ (9999/10000)*σ := by
    have h := mul_le_mul_of_nonneg_left (hprice hk10) ht.le
    apply h.trans_eq
    dsimp [t]
    field_simp [(Real.sqrt_pos.mpr (budget_pos k)).ne']
  have hsmall' : centralMangoldtMass N ≤ (unitMass r/2000)*σ := by
    apply hmass.trans
    calc
      _ = ((∫ u : ℝ, mirrorProfile u ^ 2)/(16*(k:ℝ)))*σ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hσ.le
  obtain ⟨basis,μ,T,realizes,hc,hsa,hs,heig,rank⟩ :=
    rank_from_flat_loss_budgets he hl hg hr hrank ht (a:=9999/10000) (b:=1/20000)
      (by norm_num) hbudget (by nlinarith only [hsmall',mul_nonneg (show 0≤unitMass r by
        unfold unitMass; positivity [mirrorWidth_pos hr,show 0<flatMass from (by norm_num : (0:ℝ)<33/1000).trans_le profile_mass_lower]) hσ.le])
  exact ⟨basis,μ,⟨T,realizes,hc,hsa,hs,heig⟩,rank⟩

theorem frozen_rank_of_flat_scale (scale count : ℕ → ℕ)
    (hscale : ∀ᶠ k : ℕ in atTop, 0 < scale k ∧ count k ≤ 2*scale k ∧
      (scale k:ℝ) ≤ Real.sqrt k)
    (hprice : ∀ {k : ℕ}, 10 ≤ k →
      energyConstant*(3/4+68*(scale k:ℝ)^2*(1000/99)) ≤ (999/1000)*(4*Real.sqrt (budget k))) :
    LiLiuFrozenReduction.GoalAtRank count := by
  apply frozen_rank_of_height_scale scale count hscale
  intro k hk
  exact (hprice hk).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- The flattened parabolic cells give 7√k/6 indices at the unchanged frozen threshold. -/
theorem frozen_seven_sixths_rank :
    LiLiuFrozenReduction.GoalAtRank (fun k => ⌊(7/6:ℝ)*Real.sqrt k⌋₊) := by
  apply frozen_rank_of_flat_scale flatScale _ _ energy_price_at_flatScale
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hroot.eventually_ge_atTop (3000:ℝ)] with k hk
  change 3000 ≤ Real.sqrt (k:ℝ) at hk
  exact ⟨(flatScale_enough hk).2,(flatScale_enough hk).1,by linarith only [flatScale_le k,hk]⟩

end LiLiuFlatMirror
#print axioms LiLiuFlatMirror.frozen_rank_of_height_scale
#print axioms LiLiuFlatMirror.rank_from_flat_loss_budgets
#print axioms LiLiuFlatMirror.frozen_seven_sixths_rank

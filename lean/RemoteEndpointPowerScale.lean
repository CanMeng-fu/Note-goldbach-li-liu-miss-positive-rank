import RemoteProperPowerEndpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Filter Finset

namespace LiLiuRemoteSelberg

private theorem eventual_exp_floor_between {a b : ℝ} (ha : 0<a) (hab : a<b) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      Real.exp (a*L)≤(⌊Real.exp (b*L)⌋₊:ℝ) ∧ (⌊Real.exp (b*L)⌋₊:ℝ)≤Real.exp (b*L) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := Real.tendsto_exp_atTop.comp (hl.const_mul_atTop (sub_pos.mpr hab))
  filter_upwards [hl.eventually_ge_atTop 0,he.eventually_ge_atTop 2] with N hL hg
  intro L
  have hpos := Real.one_le_exp (mul_nonneg ha.le (show 0≤L from hL))
  have hprod := mul_le_mul_of_nonneg_right (show 2≤Real.exp ((b-a)*L) from hg) (Real.exp_pos (a*L)).le
  rw [←Real.exp_add,show (b-a)*L+a*L=b*L by ring] at hprod
  exact ⟨by linarith only [Nat.lt_floor_add_one (Real.exp (b*L)),hpos,hprod],Nat.floor_le (Real.exp_pos _).le⟩

/-- Parameters for the pointwise reflected power estimate. They depend on the
modulus alone and pay for six powers of log from the full test grid. -/
theorem eventually_endpoint_power_price {F a : ℝ} (hF : 1≤F) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∃ B Y X E : ℕ, 0<B ∧ 1≤Y ∧ 2*Y^2<N ∧ Y≤X ∧ 1<X ∧
        X=⌊Real.exp (F*L)⌋₊ ∧ Real.log X≤E*Real.log 2 ∧
        L^6*endpointPowerPrice N B Y X E≤a := by
  let C := (4:ℝ)^16
  let H := higherEndpointConstant
  let K := C*(2+F)+(1+F)+(F/Real.log 2+1)*H
  have hC : 0<C := by positivity
  have hH : 0≤H := tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hFp := zero_lt_one.trans_le hF
  have hK : 0<K := by dsimp only [K]; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun x : ℝ => x^7*Real.exp (-(1/128:ℝ)*x)) atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7:ℕ) (1/128) (by norm_num)
  have hq := Real.tendsto_exp_atTop.comp (hl.const_mul_atTop (by norm_num : (0:ℝ)<1/4))
  filter_upwards [eventual_exp_floor_between (a:=1/64) (b:=1/32) (by norm_num) (by norm_num),
    eventual_exp_floor_between (a:=1/3) (b:=3/8) (by norm_num) (by norm_num),
    (ht.comp hl).eventually_le_const (div_pos ha hK),hl.eventually_ge_atTop 1,hq.eventually_gt_atTop 2,
    eventually_ge_atTop (2:ℕ)] with N hB hY hlim hL hq hN
  intro L
  let B := ⌊Real.exp ((1/32:ℝ)*L)⌋₊
  let Y := ⌊Real.exp ((3/8:ℝ)*L)⌋₊
  let X := ⌊Real.exp (F*L)⌋₊
  let E := ⌈F*L/Real.log 2⌉₊
  let G := Real.exp (-(1/128:ℝ)*L)
  have hL1 : 1≤L := hL
  have hLp := zero_lt_one.trans_le hL1
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hNexp : Real.exp L=(N:ℝ) := Real.exp_log hn
  have hB₁ : Real.exp ((1/64:ℝ)*L)≤(B:ℝ) := hB.1
  have hB₂ : (B:ℝ)≤Real.exp ((1/32:ℝ)*L) := hB.2
  have hY₁ : Real.exp ((1/3:ℝ)*L)≤(Y:ℝ) := hY.1
  have hY₂ : (Y:ℝ)≤Real.exp ((3/8:ℝ)*L) := hY.2
  have hBp : 0<B := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hB₁)
  have hYp : 0<Y := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hY₁)
  have hYX : Y≤X := Nat.floor_le_floor (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : (3/8:ℝ)≤F) hLp.le))
  have hX : N≤X := Nat.le_floor (hNexp ▸ (show Real.exp L≤Real.exp (F*L) from Real.exp_le_exp.mpr (le_mul_of_one_le_left hLp.le hF)))
  have hxlog : Real.log X≤F*L := (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hE₁ : Real.log X≤E*Real.log 2 := hxlog.trans ((div_le_iff₀ h₂).mp (Nat.le_ceil _))
  have hE₂ : (E:ℝ)≤(F/Real.log 2+1)*L := by
    have hh := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hFp.le hLp.le) h₂.le)
    change (E:ℝ)<F*L/Real.log 2+1 at hh
    rw [show F*L/Real.log 2=(F/Real.log 2)*L by ring] at hh
    linarith only [hh,hL1]
  have hs : 2*Y^2<N := by
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) Y) hY₂ 2
    rw [←Real.exp_nat_mul,show ((2:ℕ):ℝ)*((3/8:ℝ)*L)=3/4*L by push_cast; ring] at h₁
    have h₃ := mul_lt_mul_of_pos_right (show 2<Real.exp ((1/4:ℝ)*L) from hq) (Real.exp_pos ((3/4:ℝ)*L))
    rw [←Real.exp_add,show (1/4:ℝ)*L+3/4*L=L by ring,hNexp] at h₃
    exact_mod_cast (show 2*(Y:ℝ)^2<N by linarith only [h₁,h₃])
  refine ⟨B,Y,X,E,hBp,hYp,hs,hYX,by omega,rfl,hE₁,?_⟩
  have hquarter : (N:ℝ)^(1/4:ℝ)=Real.exp ((1/4:ℝ)*L) := by
    rw [Real.rpow_def_of_pos hn]; congr 1; dsimp only [L]; ring
  have hlow : 1/(Y:ℝ)≤Real.exp (-(1/3:ℝ)*L) := by
    rw [neg_mul,Real.exp_neg,one_div]; exact inv_anti₀ (Real.exp_pos _) hY₁
  have hsmall : (Real.sqrt B)⁻¹≤G := by
    calc
      _ ≤ (Real.sqrt (Real.exp ((1/64:ℝ)*L)))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (Real.exp_pos _)) (Real.sqrt_le_sqrt hB₁)
      _ = G := by rw [←Real.exp_half,←Real.exp_neg]; congr 1; ring
  have hYgain : (Y:ℝ)^(-(1/12):ℝ)≤G := by
    apply (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hY₁ (by norm_num : (-(1/12):ℝ)≤0)).trans
    rw [←Real.exp_mul]; exact Real.exp_le_exp.mpr (by nlinarith only [hLp])
  have hpowdec {x : ℝ} (hx : x≤ -(1/128:ℝ)) : Real.exp (x*L)≤G :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx hLp.le)
  have hb₁ : (B:ℝ)*(N:ℝ)^(1/4:ℝ)*(1/(Y:ℝ))≤G := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hB₂ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hlow
      (by positivity) (by positivity)).trans
    rw [hquarter,←Real.exp_add,←Real.exp_add,show (1/32:ℝ)*L+1/4*L+ -(1/3:ℝ)*L= -(5/96:ℝ)*L by ring]
    exact hpowdec (by norm_num)
  have hb₂ : (B:ℝ)*(N:ℝ)^(1/4:ℝ)/(N:ℝ)≤G := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB₂ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hn.le).trans
    rw [hquarter,←hNexp,←Real.exp_add,←Real.exp_sub,show (1/32:ℝ)*L+1/4*L-L= -(23/32:ℝ)*L by ring]
    exact hpowdec (by norm_num)
  have hxl : 1+Real.log X≤(1+F)*L := by linarith only [hxlog,hL1]
  have hG : 0≤G := (Real.exp_pos _).le
  have h₁ := mul_le_mul_of_nonneg_left hb₁ hC.le
  have h₂' := mul_le_mul_of_nonneg_left (mul_le_mul hb₂ hxl (by positivity [Real.log_natCast_nonneg X]) hG) hC.le
  have h₃ := mul_le_mul hsmall hxl (by positivity [Real.log_natCast_nonneg X]) hG
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul hE₂ hYgain (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)) hH
  have hprice : endpointPowerPrice N B Y X E≤K*L*G := by
    have h₅ := mul_le_mul_of_nonneg_right hL1 (mul_nonneg hC.le hG)
    dsimp only [endpointPowerPrice,K,C,H] at h₁ h₂' h₃ h₄ h₅ ⊢
    linear_combination h₁+h₂'+h₃+h₄+h₅
  change L^7*G≤a/K at hlim
  exact (mul_le_mul_of_nonneg_left hprice (pow_nonneg hLp.le 6)).trans
    (by linarith only [(le_div_iff₀ hK).mp hlim])

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_endpoint_power_price

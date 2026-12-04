import RemotePulseArithmetic
import FrozenReduction
import ConditionalGoldbach.Proofs.SingularBounds

noncomputable section
open Finset MeasureTheory Set ConditionalGoldbach
open GoldbachSpectral435 GoldbachSpectral435.FiniteDiscrepancy
namespace LiLiuRemotePulseCost

private theorem integral_product_bound {f g : ℝ→ℝ} (hf : Integrable (fun x => f x^2))
    (hg : Integrable (fun x => g x^2)) (heq : (∫ x,g x^2)=∫ x,f x^2) :
    |∫ x,f x*g x| ≤ ∫ x,f x^2 := by
  have hi : Integrable (fun x : ℝ => (f x^2+g x^2)/2) volume := (hf.add hg).div_const 2
  have hp (x : ℝ) : ‖f x*g x‖≤(f x^2+g x^2)/2 := by
    change |f x*g x|≤_; rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (f x+g x),sq_nonneg (f x-g x)]
  have h := MeasureTheory.norm_integral_le_of_norm_le (μ:=volume) (f:=fun x : ℝ => f x*g x) hi (Filter.Eventually.of_forall hp)
  change |∫ x,f x*g x|≤∫ x,(f x^2+g x^2)/2 at h
  rw [integral_div,integral_add hf hg,heq] at h
  linarith only [h]

private theorem signed_bound {f : ℝ→ℝ} (hf : FiniteModelWeight f) (y : ℝ) :
    |signedConvolution f y|≤3*(∫ x,f x^2) := by
  have hi : Integrable (fun x => f x^2) := (hf.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hf.hasCompactSupport.mul_right (f':=f))
  have h₁ := integral_product_bound hi (hi.comp_add_right y)
    (integral_add_right_eq_self (fun x => f x^2) y)
  have h₂ := integral_product_bound hi (hi.comp_sub_left y)
    (integral_sub_left_eq_self (fun x => f x^2) volume y)
  have hsum : sumConvolution f y = ∫ x,f x*f (y-x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hf.eq_zero_of_nonpos (by simpa only [Set.mem_Ioi,not_lt] using hx),zero_mul]
  rw [signedConvolution,FiniteModel.differenceConvolution_eq_real_integral f hf,hsum]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

/-- Even using only the elementary singular-series upper bound, the signed
continuous model is uniformly negligible on these sample-isolating tests. -/
theorem isolated_model_upper {M N H d : ℕ} [NeZero N] (hne : Even N) (hM : 4≤M)
    (hH : M=2*H) (hd : M=d*N) {a : ℝ} (ha : 0≤a) (hab : a≤beta) {f : ℝ→ℝ}
    (hf : FiniteModelWeight f) (hs : tsupport f ⊆ Icc (1/4:ℝ) (3/4)) (hz : ∀ j<H,f ((j:ℝ)/H)=0) :
    (N:ℝ)*|(continuousModel N d f).re|≤3072*Real.pi*normFunctional M f a := by
  have hf1 : ContDiff ℝ 1 f := hf.smooth.of_le (by decide)
  have hHp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hMp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hn : 0<N := NeZero.pos N
  let A := ∫ x : ℝ,f x^2
  have hA : 0≤A := integral_nonneg fun x => sq_nonneg _
  have hmass : (∫ x in (0:ℝ)..1,f x^2)=A := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz' : f x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx ⟨by linarith [(hs h).1],by linarith [(hs h).2]⟩)
    simp [hz']
  have hm := (midpoints_and_mass (by omega) hf1 hz).2
  rw [hmass] at hm
  have hEn := shell_norm_controls_derivative hM ha hab hf1 hs
  have hcost := (le_div_iff₀ (sq_pos_of_pos hHp)).mp hm
  have h2 : (M:ℝ)=2*H := by exact_mod_cast hH
  have hprod : (N:ℝ)*d=M := by exact_mod_cast (show N*d=M by rw [Nat.mul_comm,←hd])
  have hterm (j : ℕ) (hj : j∈range (2*d)) :
      |singularSeries ((j+1)*N)*signedConvolution f ((j+1:ℕ)/(d:ℝ))|≤(2*M:ℝ)*(3*A) := by
    have hp := Nat.mul_pos (Nat.succ_pos j) hn
    have hm' : (j+1)*N≤2*M := by
      rw [hd,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by have := mem_range.mp hj; omega)
    have ht : (1:ℝ)≤(((j+1)*N).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
    have hsg := singularSeries_upper_totient ((j+1)*N) (hne.mul_left _) hp
    have hs' : singularSeries ((j+1)*N)≤(2*M:ℝ) :=
      hsg.trans ((div_le_self (Nat.cast_nonneg _) ht).trans (by exact_mod_cast hm'))
    rw [abs_mul,abs_of_nonneg (singularSeries_pos _).le]
    exact mul_le_mul hs' (signed_bound hf _) (abs_nonneg _) (by positivity)
  have hre : (continuousModel N d f).re = ∑ j∈range (2*d),singularSeries ((j+1)*N)*signedConvolution f ((j+1:ℕ)/(d:ℝ)) := by
    simp [continuousModel,Complex.re_sum]
  rw [hre]
  have hup := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_two] at hup
  apply (mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg N)).trans
  calc
    _ = 12*((N:ℝ)*d)*M*A := by ring
    _ = 48*(A*H^2) := by rw [hprod,h2]; ring
    _ ≤ 48*(64*Real.pi*normFunctional M f a) := mul_le_mul_of_nonneg_left (hcost.trans hEn) (by norm_num)
    _ = _ := by ring

/-- Uniform upper bound on the genuine residual, valid for every integral
dilation and arbitrary signs on all its odd samples. -/
theorem isolated_residual_upper {M N H d : ℕ} [NeZero N] (hne : Even N) (hM : 4≤M)
    (hH : M=2*H) (hd : M=d*N) (hdp : 0<d) (hbig : Real.exp 10<(N:ℝ))
    (grh : LiLiuPositiveRank.frozenLocalGRH N) (ha : alpha N<beta) {f : ℝ→ℝ}
    (hf : FiniteModelWeight f) (hs : tsupport f ⊆ Icc (1/4:ℝ) (3/4)) (hz : ∀ j<H,f ((j:ℝ)/H)=0) :
    let x := testVector N (d*N) (Nat.mul_pos hdp (NeZero.pos N)) f hf
    (N:ℝ)*(paperInner (residualOperator ha N x) x).re≤4096*Real.pi*‖x‖^2 := by
  intro x
  have hm := exact_form N d hdp hne hbig grh ha f hf
  change ‖x‖^2=normFunctional (d*N) f (alpha N) ∧ paperInner (residualOperator ha N x) x=_ at hm
  have har := congrArg Complex.re hm.2
  simp only [Complex.sub_re,←hd] at har
  have hnorm := hm.1
  rw [←hd] at hnorm
  have hn : 0≤alpha N := by
    have hN : 1<(N:ℝ) := lt_trans (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<10)) hbig
    exact (one_div_pos.mpr (Real.log_pos hN)).le
  have hf1 : ContDiff ℝ 1 f := hf.smooth.of_le (by decide)
  have hpos : 0≤normFunctional M f (alpha N) := hnorm ▸ sq_nonneg _
  have hlog := Real.log_le_rpow_div (Nat.cast_nonneg M : (0:ℝ)≤M) (by norm_num : (0:ℝ)<1/2)
  rw [←Real.sqrt_eq_rpow] at hlog
  have hln : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤M))
  have hln2 : (Real.log M)^2≤4*(M:ℝ) := by
    have h := pow_le_pow_left₀ hln (show Real.log M≤2*Real.sqrt M by linarith only [hlog]) 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg M)] at h; linarith only [h]
  have ha' := isolated_arithmetic_upper hM hH hd hn ha.le hf1 hs hz
  have hc := isolated_model_upper hne hM hH hd hn ha.le hf hs hz
  have hscaled : (N:ℝ)*(arithmetic N M f).re≤1024*Real.pi*normFunctional M f (alpha N) := by
    apply (mul_le_mul_iff_left₀ (show 0<(M:ℝ) by exact_mod_cast (by omega : 0<M))).mp
    nlinarith only [ha',mul_le_mul_of_nonneg_right hln2 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256) Real.pi_pos.le) hpos)]
  rw [har,hnorm]
  linarith only [hscaled,hc,mul_le_mul_of_nonneg_left (neg_le_abs (continuousModel N d f).re) (Nat.cast_nonneg N : (0:ℝ)≤N)]

open Filter LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology

/-- Comparison to the original frozen cutoff, uniform in every remote dilation. -/
theorem eventually_isolated_price : ∀ᶠ N : ℕ in atTop, 4096*Real.pi/(N:ℝ)<cutoff N := by
  obtain ⟨σ,hσ,hfloor⟩ := frozen_product_and_floor.2
  let A := Real.exp 2/(2*Real.pi)
  let B := 256*(∫ u : ℝ,deriv mirrorProfile u^2)/(∫ u : ℝ,mirrorProfile u^2)
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := div_pos (mul_pos (by norm_num) mirror_energy_pos) mirror_mass_pos
  let H := Real.sqrt (A*(1+B))
  have hH : 0<H := Real.sqrt_pos.mpr (by positivity)
  let C := 4*(4096*Real.pi)*H
  have hC : 0<C := by dsimp [C]; positivity
  have hlim : Tendsto (fun N : ℕ => (Real.log N)^2/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Function.comp_def,Real.rpow_ofNat,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlim.eventually_lt_const (div_pos hσ hC),eventually_ge_atTop (4:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with N hsmall hN hlog
  let L := Real.log N
  let k := max 1 ⌊L^2⌋₊
  change 1≤L at hlog
  have hNp : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hk : (k:ℝ)≤L^2 := by
    dsimp only [k]; rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_pow₀ hlog) (Nat.floor_le (sq_nonneg _))
  have hL4 : 1≤(L^2)^2 := one_le_pow₀ (one_le_pow₀ hlog)
  let U := A*(1+B*(k:ℝ)^2)
  have hU : 0<U := by dsimp [U]; positivity
  have hroot : Real.sqrt U ≤ H*L^2 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,show H^2=A*(1+B) from Real.sq_sqrt (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hB.le
    dsimp only [U]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hL4 hh) hA.le]
  have hcut : cutoff N=LiLiuPositiveRank.singularSeries N/(4*Real.sqrt U) := by
    dsimp [cutoff,U,A,B,k,L]; ring_nf
  change L^2/(N:ℝ)<σ/C at hsmall
  have hprice := (div_lt_div_iff₀ hNp hC).mp hsmall
  rw [hcut]
  apply (div_lt_div_iff₀ hNp (mul_pos (by norm_num) (Real.sqrt_pos.mpr hU))).mpr
  dsimp only [C] at hprice
  nlinarith only [hprice,mul_le_mul_of_nonneg_left hroot (by positivity : 0≤4*(4096*Real.pi)),mul_le_mul_of_nonneg_right (hfloor N) hNp.le]

end LiLiuRemotePulseCost

#print axioms LiLiuRemotePulseCost.isolated_model_upper
#print axioms LiLiuRemotePulseCost.isolated_residual_upper
#print axioms LiLiuRemotePulseCost.eventually_isolated_price

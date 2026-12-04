import RemotePrimeShellClasses
import RemoteLowSieveFactor
import HardyBridge

noncomputable section
open Finset Filter LiLiuPositiveRank LiLiuRemoteSelberg
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open scoped Topology
namespace LiLiuRemotePrefix

theorem shell_prime_card {R : ℕ} (hR : 1≤R) :
    ((shellPrimes R).card:ℝ)*Real.log R≤2*Real.log 4*R := by
  have sum₁ : ((shellPrimes R).card:ℝ)*Real.log R≤∑ p∈shellPrimes R,Real.log p := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun p hp => Real.log_le_log (by exact_mod_cast (by omega : 0<R) : 0<(R:ℝ)) (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
  have ht : Chebyshev.theta (2*R:ℕ)-Chebyshev.theta R=∑ p∈shellPrimes R,Real.log p := by
    simp only [Chebyshev.theta,Nat.floor_natCast,shellPrimes,sum_filter]
    linarith only [sum_Ioc_consecutive (fun p : ℕ => if p.Prime then Real.log p else 0) (Nat.zero_le R) (show R≤2*R by omega)]
  rw [←ht] at sum₁
  have hb := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (2*R) : (0:ℝ)≤(2*R:ℕ))
  push_cast at hb sum₁
  linarith only [sum₁,hb,Chebyshev.theta_nonneg (R:ℝ)]

theorem singular_split (n : ℕ) :
    ConditionalGoldbach.singularSeries n=(2*(∏' p : ℕ,twinFactor p))*CentralSelberg.singular n := by
  rw [LiLiuHardyBridge.singularSeries_agrees]
  unfold LiLiuPositiveRank.singularSeries CentralSelberg.singular
  congr 1
  apply prod_congr rfl
  intro p hp
  have h : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
  field_simp [ne_of_gt (sub_pos.mpr h)]; ring

/-- On the physical range up to N^5, the squared singular series costs an
arbitrarily small multiple of a single log N. -/
theorem eventually_singular_sq_small {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 1≤n → n≤N^5 → (ConditionalGoldbach.singularSeries n)^2≤δ*Real.log N := by
  let K := 2*(∏' p : ℕ,twinFactor p)
  have hpow := eventually_singular_le_log_rpow (1/4:ℝ) (by norm_num)
  have ht : Tendsto (fun N : ℕ => N^5) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hS := Real.tendsto_sqrt_atTop.comp hlog
  filter_upwards [ht.eventually hpow,hlog.eventually_ge_atTop 1,hS.eventually_ge_atTop (3*K^2/δ),eventually_ge_atTop (2:ℕ)]
    with N hN hL hprice hn
  intro n h1 hle
  let L := Real.log (N:ℝ)
  change 1≤L at hL
  have hLp : 0<L := by linarith
  have hbig : n≤(N^5)^2 := hle.trans (Nat.le_self_pow (by decide) _)
  have hh := hN n h1 hbig
  rw [Nat.cast_pow,Real.log_pow] at hh
  change CentralSelberg.singular n≤(5*L)^(1/4:ℝ) at hh
  have hpos : 0≤CentralSelberg.singular n := by
    apply prod_nonneg; intro p hp
    have : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
    positivity
  have hs := pow_le_pow_left₀ hpos hh 2
  have hp : ((5*L)^(1/4:ℝ))^2=Real.sqrt (5*L) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),Real.sqrt_eq_rpow]
    norm_num
  rw [hp,Real.sqrt_mul (by norm_num)] at hs
  have hK := (div_le_iff₀ hδ).mp hprice
  change 3*K^2≤Real.sqrt L*δ at hK
  rw [singular_split,mul_pow]
  change K^2*(CentralSelberg.singular n)^2≤δ*L
  calc
    _ ≤ K^2*(Real.sqrt 5*Real.sqrt L) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ 3*K^2*Real.sqrt L := by nlinarith only [mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ : Real.sqrt 5≤3) (mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg L))]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg L),congrArg (fun y : ℝ => y*δ) (Real.sq_sqrt hLp.le)]

theorem eventually_shell_size : ∀ᶠ N : ℕ in atTop, N ≤ samplingShell N ∧ 6*samplingShell N≤N^5 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsm : ∀ᶠ y : ℝ in atTop, y^6*Real.exp (-y)≤1/2 :=
    (show Tendsto (fun y : ℝ => y^6*Real.exp (-y)) atTop (𝓝 0) by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6:ℕ) 1 zero_lt_one).eventually_le_const (by norm_num)
  filter_upwards [hlog.eventually hsm,hlog.eventually_ge_atTop 1,eventually_ge_atTop (6:ℕ)] with N h hL hn
  let L := Real.log N
  let Y := ⌈L^6⌉₊
  have hnp : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  change 1≤L at hL
  change L^6*Real.exp (-L)≤1/2 at h
  rw [Real.exp_neg,Real.exp_log hnp,←div_eq_mul_inv] at h
  have hy : (Y:ℝ)≤N := (Nat.ceil_lt_add_one (by positivity : 0≤L^6)).le.trans
    (by
      have hn' : (6:ℝ)≤N := by exact_mod_cast hn
      linarith only [(div_le_iff₀ hnp).mp h,hn'])
  have hy' : Y≤N := by exact_mod_cast hy
  have hp : 1≤Y := by exact_mod_cast (one_le_pow₀ hL (n:=6)).trans (Nat.le_ceil _)
  change N≤(N*Y)^2 ∧ 6*(N*Y)^2≤N^5
  constructor
  · exact (Nat.le_mul_of_pos_right N hp).trans (Nat.le_self_pow (by decide) _)
  · calc
      _ ≤ N*(N*N)^2 := by gcongr
      _ = _ := by ring

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.shell_prime_card
#print axioms LiLiuRemotePrefix.singular_split
#print axioms LiLiuRemotePrefix.eventually_singular_sq_small
#print axioms LiLiuRemotePrefix.eventually_shell_size

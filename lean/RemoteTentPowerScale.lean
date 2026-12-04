import RemoteTentLength
import RemoteTentPowerError
import FrozenPrimeTentGram
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WeakPNT

noncomputable section
open Finset Filter LiLiuPositiveRank
namespace LiLiuRemotePrefix

/-- The product over all integers from 3 is a lower comparison for the
true twin-prime product. Its finite products telescope. -/
theorem twin_product_ge_half : (1/2:ℝ) ≤ ∏' p : ℕ,twinFactor p := by
  let f (n : ℕ) : ℝ := if 3 ≤ n then 1-1/((n:ℝ)-1)^2 else 1
  have hf (n : ℕ) : 0 ≤ f n := by
    dsimp [f]; split_ifs with h
    · have hn : (3:ℝ) ≤ n := by exact_mod_cast h
      apply sub_nonneg.mpr
      apply (div_le_one (sq_pos_of_pos (by linarith : 0<(n:ℝ)-1))).mpr
      nlinarith only [sq_nonneg ((n:ℝ)-2),hn]
    · norm_num
  have hc (n : ℕ) : f n ≤ twinFactor n := by
    by_cases h : 3 ≤ n
    · dsimp [f,twinFactor]; rw [ite_eq_left h]; split_ifs <;> first | rfl | linarith [one_div_nonneg.mpr (sq_nonneg ((n:ℝ)-1))]
    · have hn : ¬(n.Prime ∧ 2<n) := fun hh => h hh.2
      simp [f,twinFactor,h,hn]
  have prod (m : ℕ) : (∏ i∈range (m+3),f i)=((m:ℝ)+2)/(2*((m:ℝ)+1)) := by
    induction m with
    | zero => norm_num [Finset.prod_range_succ,f]
    | succ m ih =>
      rw [show m+1+3=m+3+1 by omega,prod_range_succ,ih]
      dsimp [f]
      push_cast
      have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
      rw [show (m:ℝ)+3-1=(m:ℝ)+2 by ring]
      field_simp [show (m:ℝ)+2 ≠ 0 by linarith]
      ring
  apply ge_of_tendsto frozen_product_and_floor.1.hasProd.tendsto_prod_nat
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
  apply le_trans _ (Finset.prod_le_prod₀ (fun i _ => hf i) (fun i _ => hc i))
  rw [prod]
  apply (le_div_iff₀ (by positivity : 0<2*((m:ℝ)+1))).mpr
  linarith

theorem singular_series_ge_one (N : ℕ) : 1 ≤ ConditionalGoldbach.singularSeries N := by
  rw [singular_split]
  have h := twin_product_ge_half
  have hbase : 1 ≤ 2*(∏' p : ℕ,twinFactor p) := by linarith
  exact one_le_mul_of_one_le_of_one_le hbase
    (Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.singular_one_le N)

/-- Explicit version of the Costa-Pereira/Chebyshev square-root bound for
the total mass of all higher powers. Every cutoff is an integer. -/
theorem windowPowerMass_le_seventeen_sqrt {A m M : ℕ} (hA : 0<A) (hend : A+m ≤ M+1) :
    windowPowerMass A m ≤ 17*Real.sqrt (M:ℝ) := by
  apply (windowPowerMass_le A m M hA hend).trans
  rcases M with _|M
  · simp [Chebyshev.psi_zero,Chebyshev.theta_zero]
  let x : ℝ := M+1
  have hx : 1 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) M]
  have hr (n : ℕ) (hn : 2 ≤ n) : Chebyshev.psi (x^(1/(n:ℝ))) ≤ (Real.log 4+4)*Real.sqrt x := by
    grw [Chebyshev.psi_le_const_mul_self (by positivity),Real.sqrt_eq_rpow]; gcongr; norm_cast
  have hlog : Real.log 4 ≤ 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith only [Real.log_two_lt_d9]
  have hsum := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [←one_div,←one_div,←one_div] at hsum
  have hfinal : Chebyshev.psi x-Chebyshev.theta x ≤ 17*Real.sqrt x := by
    nlinarith only [hsum,hr 2 le_rfl,hr 3 (by decide),hr 5 (by decide),
      mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg x),Real.sqrt_nonneg x]
  simpa only [Nat.cast_succ,x] using hfinal

/-- Whenever the occupied blocks satisfy J ≤ n, the higher-power penalty
is uniformly absorbed by a fixed multiple of the model variance price. -/
theorem tent_sqrt_price {N A d m J h n : ℕ} (hend : A+m<d*N)
    (hJ : 0<J) (hJn : J ≤ n) (hlen : n*(2*h) ≤ m) :
    19*((h:ℝ)*Real.sqrt (d*N:ℕ)) ≤ Real.sqrt (((2*h:ℕ):ℝ)*variancePrice N d J) := by
  let M := d*N
  change 19*((h:ℝ)*Real.sqrt (M:ℝ)) ≤ _
  apply (Real.le_sqrt (by positivity) (mul_nonneg (Nat.cast_nonneg _) (variancePrice_nonneg N d J))).mpr
  have hJr : 0<(J:ℝ) := Nat.cast_pos.mpr hJ
  have hjh : (J:ℝ)*(2*(h:ℝ)) ≤ M := by
    exact_mod_cast (Nat.mul_le_mul_right (2*h) hJn).trans (hlen.trans (by dsimp [M]; omega))
  have hcost := model_price_floor N d J
  have hsm : 98*(M:ℝ)^2/(J:ℝ) ≤ variancePrice N d J := by
    apply le_trans _ hcost
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (singular_series_ge_one N)) hJr.le
  have hs := mul_le_mul_of_nonneg_left hsm (Nat.cast_nonneg (α:=ℝ) (2*h))
  apply le_trans _ hs
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg M),←mul_div_assoc,le_div_iff₀ hJr]
  push_cast
  have hq := mul_le_mul_of_nonneg_left hjh (by positivity : 0 ≤ (h:ℝ)*(M:ℝ))
  nlinarith only [hq,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sq_nonneg (M:ℝ))]

theorem eventually_power_mass_le {C : ℝ} (hC : 1<C) :
    ∀ᶠ M : ℕ in atTop, ∀ {A m : ℕ}, 0<A → A+m ≤ M+1 →
      windowPowerMass A m ≤ C*Real.sqrt (M:ℝ) := by
  have ratio (a : ℝ) (ha : 0<a) :
      Tendsto (fun x : ℝ => Chebyshev.psi (x^a)/x^a) atTop (nhds 1) :=
    Chebyshev.tendsto_psi_div_atTop.comp (tendsto_rpow_atTop ha)
  have small (a : ℝ) (ha : 0<a) (hb : a<1/2) :
      Tendsto (fun x : ℝ => Chebyshev.psi (x^a)/Real.sqrt x) atTop (nhds 0) := by
    have ht := (ratio a ha).mul (tendsto_rpow_neg_atTop (sub_pos.mpr hb))
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hp := Real.rpow_pos_of_pos hx a
    change Chebyshev.psi (x^a)/x^a*x^(-(1/2-a))=_
    rw [neg_sub,Real.rpow_sub hx,Real.sqrt_eq_rpow]
    field_simp
  have big : Tendsto (fun x : ℝ => Chebyshev.psi (x^(1/2:ℝ))/Real.sqrt x) atTop (nhds 1) := by
    simpa only [Real.sqrt_eq_rpow] using ratio (1/2) (by norm_num)
  have ht := (big.add (small (1/3) (by norm_num) (by norm_num))).add (small (1/5) (by norm_num) (by norm_num))
  simp only [add_zero] at ht
  have hn := ht.eventually (gt_mem_nhds hC)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hn,eventually_ge_atTop (1:ℕ)] with M hsum hM
  intro A m hA hend
  let x := (M:ℝ)
  have hx : 0<x := Nat.cast_pos.mpr hM
  change Chebyshev.psi (x^(1/2:ℝ))/Real.sqrt x+Chebyshev.psi (x^(1/3:ℝ))/Real.sqrt x+
    Chebyshev.psi (x^(1/5:ℝ))/Real.sqrt x<C at hsum
  rw [←add_div,←add_div] at hsum
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  simp only [←one_div] at h
  exact (windowPowerMass_le A m M hA hend).trans (h.trans ((div_lt_iff₀ (Real.sqrt_pos.mpr hx)).mp hsum).le)

/-- The higher powers consume at most one sixteenth of the square-root
variance price for all sufficiently large endpoints, uniformly in the
modulus, location and occupied block parameters. -/
theorem eventually_power_absorbed :
    ∃ M₀ : ℕ, ∀ {N A d m J h n : ℕ}, M₀ ≤ d*N → 0<A → A+m<d*N →
      0<J → J ≤ n → n*(2*h) ≤ m →
      (h:ℝ)*windowPowerMass A (n*(2*h)) ≤ (1/16:ℝ)*Real.sqrt (((2*h:ℕ):ℝ)*variancePrice N d J) := by
  obtain ⟨M₀,h₀⟩ := eventually_atTop.mp (eventually_power_mass_le (C:=19/16) (by norm_num))
  refine ⟨M₀,?_⟩
  intro N A d m J h n hM hA hend hJ hJn hlen
  have hp := h₀ (d*N) hM hA (show A+n*(2*h) ≤ d*N+1 by omega)
  have hc := tent_sqrt_price hend hJ hJn hlen
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) h),hc]

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.twin_product_ge_half
#print axioms LiLiuRemotePrefix.singular_series_ge_one
#print axioms LiLiuRemotePrefix.windowPowerMass_le_seventeen_sqrt
#print axioms LiLiuRemotePrefix.tent_sqrt_price
#print axioms LiLiuRemotePrefix.eventually_power_mass_le
#print axioms LiLiuRemotePrefix.eventually_power_absorbed

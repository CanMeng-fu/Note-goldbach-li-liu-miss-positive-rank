import Mathlib

open Finset Filter Set
open scoped Topology

namespace LiLiuRemoteSelberg

private theorem inverse_three_halves_prefix (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (j:ℝ)^(-(3/2:ℝ)) ≤ 3 := by
  by_cases hz : J = 0
  · simp [hz]
  have hJ : 1 ≤ J := by omega
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  let f (x : ℝ) := x^(-(3/2:ℝ))
  have hanti : AntitoneOn f (Set.Icc (1:ℝ) J) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy (by norm_num)
  have hsum := AntitoneOn.sum_le_integral_Ico hJ hanti
  have hint : (∫ x in (1:ℝ)..(J:ℝ), f x) ≤ 2 := by
    have hzero : (0:ℝ) ∉ Set.uIcc (1:ℝ) J := by
      rw [Set.uIcc_of_le hJ']; simp
    unfold f
    rw [integral_rpow (Or.inr ⟨by norm_num,hzero⟩), Real.one_rpow]
    have hnon := Real.rpow_nonneg (Nat.cast_nonneg J) (-(3/2:ℝ)+1)
    apply (div_le_iff_of_neg (by norm_num : -(3/2:ℝ)+1<0)).mpr
    linarith only [hnon]
  rw [← Finset.sum_erase_add (Finset.Icc 1 J) _ (Finset.left_mem_Icc.mpr hJ)]
  simp only [Finset.Icc_erase_left, Nat.cast_one,Real.one_rpow]
  have htail : (∑ j ∈ Finset.Ico 2 (J+1), (j:ℝ)^(-(3/2:ℝ))) ≤ 2 := by
    rw [← Finset.sum_Ico_add' (fun j : ℕ => (j:ℝ)^(-(3/2:ℝ))) 1 J 1]
    exact hsum.trans hint
  rw [show Finset.Ioc 1 J = Finset.Ico 2 (J+1) by
    ext n; simp only [Finset.mem_Ioc,Finset.mem_Ico]; omega]
  linarith only [htail]

theorem shift_gradient_mass_le (A J : ℕ) {N : ℕ} (hN : 0<N) :
    (∑ p ∈ Finset.Icc 1 A, ∑ j ∈ Finset.Icc 1 J,
      Real.sqrt (p:ℝ) / ((j*N:ℕ):ℝ)^(3/2:ℝ)) ≤ 4*((A:ℝ)/N)^(3/2:ℝ) := by
  have hN' : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hA : (A:ℝ)*Real.sqrt A = (A:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1 + 1/2 by norm_num]
    rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg A) zero_le_one (by norm_num),Real.rpow_one]
  have hinner (p : ℕ) (hp : p ∈ Finset.Icc 1 A) :
      (∑ j ∈ Finset.Icc 1 J, Real.sqrt p / ((j*N:ℕ):ℝ)^(3/2:ℝ)) ≤
        Real.sqrt A/(N:ℝ)^(3/2:ℝ)*3 := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 J, Real.sqrt A/(N:ℝ)^(3/2:ℝ)*(j:ℝ)^(-(3/2:ℝ)) := by
        apply sum_le_sum fun j _ => ?_
        rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Real.rpow_neg (Nat.cast_nonneg _)]
        simp only [div_eq_mul_inv,mul_inv_rev,←mul_assoc]
        gcongr
        exact_mod_cast (Finset.mem_Icc.mp hp).2
      _ = (Real.sqrt A/(N:ℝ)^(3/2:ℝ))*(∑ j ∈ Finset.Icc 1 J, (j:ℝ)^(-(3/2:ℝ))) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_three_halves_prefix J) (by positivity)
  calc
    _ ≤ ∑ _p ∈ Finset.Icc 1 A, Real.sqrt A/(N:ℝ)^(3/2:ℝ)*3 := sum_le_sum hinner
    _ = 3*((A:ℝ)/N)^(3/2:ℝ) := by
      simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,
        Real.div_rpow (Nat.cast_nonneg _) hN'.le]
      rw [← hA]
      ring
    _ ≤ _ := by gcongr; norm_num

theorem tendsto_shift_gradient_log_mul (m : ℕ) {h : ℝ} (hh : 0<h) :
    Tendsto (fun N : ℕ => (Real.log N)^m *
      ((⌊Real.exp ((1-h)*Real.log N)⌋₊:ℝ)/N)^(3/2:ℝ)) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun x : ℝ => x^m*Real.exp (-(h*(3/2))*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ) (h*(3/2)) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.comp hl)
  · filter_upwards with N
    exact mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (Real.rpow_nonneg (by positivity) _)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
    have hN' : 0<(N:ℝ) := by exact_mod_cast hn
    let L := Real.log N
    have hid : Real.exp ((1-h)*L)/(N:ℝ) = Real.exp (-h*L) := by
      rw [show (N:ℝ) = Real.exp L from (Real.exp_log hN').symm,← Real.exp_sub]
      congr 1
      ring
    have hfloor := (div_le_div_of_nonneg_right (Nat.floor_le (Real.exp_pos ((1-h)*L)).le) hN'.le).trans_eq hid
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.log_natCast_nonneg _) _)
    refine (Real.rpow_le_rpow (by positivity) hfloor (by norm_num : (0:ℝ)≤3/2)).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    dsimp only [L, Function.comp_apply]
    ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shift_gradient_mass_le
#print axioms LiLiuRemoteSelberg.tendsto_shift_gradient_log_mul

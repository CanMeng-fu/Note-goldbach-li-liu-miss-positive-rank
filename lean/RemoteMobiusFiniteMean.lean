import RemoteSignedMobiusDensity

noncomputable section
open Finset ArithmeticFunction
namespace LiLiuRemoteSelberg

theorem truncated_mobius_square_prefix (R Y : ℕ) :
    |(∑ n∈Icc 1 Y,(truncatedMobius R n)^2)-(Y:ℝ)*mobiusDensity R|≤(R:ℝ)^2 := by
  let S := Icc 1 R
  let m (d : ℕ) := (moebius d:ℝ)
  have pair (d e n : ℕ) : (m d*divisorFlag d n)*(m e*divisorFlag e n)=
      (if Nat.lcm d e∣n then m d*m e else 0) := by
    by_cases hd : d∣n <;> by_cases he : e∣n <;> simp [divisorFlag,Nat.lcm_dvd_iff,hd,he]
  have hcount (d : ℕ) (hd : d∈S) (e : ℕ) (he : e∈S) :
      (∑ n∈Icc 1 Y,if Nat.lcm d e∣n then m d*m e else 0)=m d*m e*((Y/Nat.lcm d e:ℕ):ℝ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,prefix_multiple_count (Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1)]; ring
  have hrow (n : ℕ) : (truncatedMobius R n)^2=∑ d∈S,∑ e∈S,if Nat.lcm d e∣n then m d*m e else 0 := by
    change (∑ d∈S,m d*divisorFlag d n)^2=_
    rw [sq,sum_mul]
    apply sum_congr rfl fun d _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun e _ => pair d e n
  have hsum : (∑ n∈Icc 1 Y,(truncatedMobius R n)^2)=∑ d∈S,∑ e∈S,m d*m e*((Y/Nat.lcm d e:ℕ):ℝ) := by
    simp only [hrow]; rw [sum_comm]; apply sum_congr rfl fun d hd => ?_
    rw [sum_comm]; exact sum_congr rfl (hcount d hd)
  have hprice (d : ℕ) (hd : d∈S) (e : ℕ) (he : e∈S) :
      |m d*m e*((Y/Nat.lcm d e:ℕ):ℝ)-(Y:ℝ)*(m d*m e/Nat.lcm d e)|≤1 := by
    let k := Nat.lcm d e
    have hk : 0<k := Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
    have hk' : (0:ℝ)<k := Nat.cast_pos.mpr hk
    have hlo : ((Y/k:ℕ):ℝ)≤(Y:ℝ)/k := (le_div_iff₀ hk').mpr (by exact_mod_cast Nat.div_mul_le_self Y k)
    have hhi : (Y:ℝ)/k<((Y/k:ℕ):ℝ)+1 := (div_lt_iff₀ hk').mpr (by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ Y hk)
    have hm (i : ℕ) : |m i|≤1 := by dsimp only [m]; exact_mod_cast abs_moebius_le_one (n:=i)
    have heq : m d*m e*((Y/k:ℕ):ℝ)-(Y:ℝ)*(m d*m e/k)=m d*m e*(((Y/k:ℕ):ℝ)-(Y:ℝ)/k) := by ring
    change |m d*m e*((Y/k:ℕ):ℝ)-(Y:ℝ)*(m d*m e/k)|≤1
    rw [heq,abs_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hlo)]
    apply (mul_le_of_le_one_left (by linarith only [hlo]) (mul_le_one₀ (hm d) (abs_nonneg _) (hm e))).trans
    linarith only [hhi]
  rw [hsum]
  change |(∑ d∈S,∑ e∈S,m d*m e*((Y/Nat.lcm d e:ℕ):ℝ))-(Y:ℝ)*(∑ d∈S,∑ e∈S,m d*m e/Nat.lcm d e)|≤_
  simp only [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun d hd => (abs_sum_le_sum_abs ..).trans (sum_le_sum (hprice d hd)))).trans_eq
  simp [S,sq]

theorem truncated_mobius_dyadic_energy {R Y : ℕ} (hR : 1≤R) (hY : R^2≤Y) :
    (∑ n∈Ioc Y (2*Y),(truncatedMobius R n)^2*(n:ℝ)⁻¹)≤8*harmonicPrefix R+1 := by
  have hY0 : 0<Y := (Nat.pow_pos (by omega : 0<R) (n:=2)).trans_le hY
  have hYr : (0:ℝ)<Y := Nat.cast_pos.mpr hY0
  have hb := (abs_le.mp (truncated_mobius_square_prefix R (2*Y))).2
  have hq := (mobius_density_bound R).2
  have hsq : (R:ℝ)^2≤Y := by exact_mod_cast hY
  have hpre : (∑ n∈Icc 1 (2*Y),(truncatedMobius R n)^2)≤(Y:ℝ)*(8*harmonicPrefix R+1) := by
    push_cast at hb; linarith only [hb,hsq,mul_le_mul_of_nonneg_left hq hYr.le]
  have hh : Ioc Y (2*Y)⊆Icc 1 (2*Y) := fun n hn => mem_Icc.mpr ⟨(Nat.zero_le Y).trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  calc
    _ ≤ ∑ n∈Ioc Y (2*Y),(truncatedMobius R n)^2*(Y:ℝ)⁻¹ := by
      apply sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (inv_anti₀ hYr (Nat.cast_le.mpr (mem_Ioc.mp hn).1.le)) (sq_nonneg _)
    _ ≤ (∑ n∈Icc 1 (2*Y),(truncatedMobius R n)^2)*(Y:ℝ)⁻¹ := by
      rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => sq_nonneg _)) (inv_nonneg.mpr hYr.le)
    _ ≤ _ := by rw [←div_eq_mul_inv]; apply (div_le_iff₀ hYr).mpr; simpa [mul_comm] using hpre

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.truncated_mobius_square_prefix
#print axioms LiLiuRemoteSelberg.truncated_mobius_dyadic_energy

import RemoteLcmHarmonic

noncomputable section
open Finset ArithmeticFunction
namespace LiLiuRemoteSelberg

/-- On the critical line the energy of the coefficients of the first
factor grows only logarithmically, uniformly in the Möbius cutoff. -/
theorem truncated_mobius_harmonic_energy (R B : ℕ) :
    (∑ n∈Icc 1 B,(truncatedMobius R n)^2*(n:ℝ)⁻¹)≤harmonicPrefix B*(harmonicPrefix R)^3 := by
  let J := Icc 1 R
  let S := Icc 1 B
  let v (d n : ℕ) := divisorFlag d n
  have hv (d n : ℕ) : 0≤v d n := by dsimp [v,divisorFlag]; split_ifs <;> norm_num
  have hpre (n : ℕ) : |truncatedMobius R n|≤∑ d∈J,v d n := by
    unfold truncatedMobius
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum fun d _ => ?_
    rw [abs_mul,abs_of_nonneg (hv d n)]
    have hd : |(moebius d:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=d)
    exact mul_le_of_le_one_left (hv d n) hd
  have heq (n : ℕ) : (∑ d∈J,v d n)^2*(n:ℝ)⁻¹=∑ d∈J,∑ e∈J,if Nat.lcm d e∣n then (n:ℝ)⁻¹ else 0 := by
    simp only [sq,sum_mul,mul_sum]
    apply sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    by_cases hd : d∣n <;> by_cases he : e∣n <;> simp [v,divisorFlag,Nat.lcm_dvd_iff,hd,he]
  have hB : 0≤harmonicPrefix B := by unfold harmonicPrefix; positivity
  calc
    _ ≤ ∑ n∈S,(∑ d∈J,v d n)^2*(n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro n _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hpre n) 2
    _ = ∑ d∈J,∑ e∈J,∑ n∈S,if Nat.lcm d e∣n then (n:ℝ)⁻¹ else 0 := by
      simp only [heq]; rw [sum_comm]
      apply sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ d∈J,∑ e∈J,(Nat.lcm d e:ℝ)⁻¹*harmonicPrefix B := by
      apply sum_le_sum fun d hd => sum_le_sum fun e he => ?_
      exact multiple_inverse_mass B _ (Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1)
    _ ≤ _ := by
      simp only [←sum_mul]
      exact (mul_le_mul_of_nonneg_right (reciprocal_lcm_bound R) hB).trans_eq (mul_comm ..)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.truncated_mobius_harmonic_energy

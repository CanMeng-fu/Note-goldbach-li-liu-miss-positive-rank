import RemoteCoprimeMobiusWeight
import RemoteLcmHarmonic

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

def mobiusDensity (R : ℕ) : ℝ := ∑ d∈Icc 1 R,∑ e∈Icc 1 R,(moebius d:ℝ)*moebius e/Nat.lcm d e

def mobiusMultipleWeight (R g : ℕ) : ℝ := ∑ d∈Icc 1 R,if g∣d then (moebius d:ℝ)/d else 0

theorem mobius_multiple_weight_bound (R : ℕ) {g : ℕ} (hg : 0<g) : |mobiusMultipleWeight R g|≤2/(g:ℝ) := by
  let f (k : ℕ) := coprimeMobius g k/(k:ℝ)
  have hmul (k : ℕ) : (moebius (g*k):ℝ)=(moebius g:ℝ)*coprimeMobius g k := by
    by_cases h : k.Coprime g
    · simp only [coprimeMobius,ite_eq_left h]; exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime h.symm
    · have hzero := moebius_eq_zero_of_not_squarefree (fun hs : Squarefree (g*k) => h (Nat.coprime_of_squarefree_mul hs).symm)
      simp [coprimeMobius,h,hzero]
  have he : mobiusMultipleWeight R g=(moebius g:ℝ)/(g:ℝ)*(∑ k∈Icc 1 (R/g),f k) := by
    rw [mobiusMultipleWeight,←sum_filter,prefix_multiples hg,sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hg h),mul_sum]
    apply sum_congr rfl fun k _ => ?_; rw [hmul,Nat.cast_mul]; dsimp only [f]; ring
  rw [he,abs_mul,abs_div,show |(g:ℝ)|=(g:ℝ) from abs_of_nonneg (Nat.cast_nonneg g)]
  have hmu : |(moebius g:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=g)
  exact (mul_le_mul (div_le_div_of_nonneg_right hmu (Nat.cast_nonneg _))
    (restricted_mobius_harmonic_bound g (R/g)) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem mobius_density_diagonal (R : ℕ) :
    mobiusDensity R=∑ g∈Icc 1 R,(g.totient:ℝ)*(mobiusMultipleWeight R g)^2 := by
  let S := Icc 1 R
  let a (g d : ℕ) : ℝ := if g∣d then (moebius d:ℝ)/d else 0
  have row (d : ℕ) (hd : d∈S) (e : ℕ) (he : e∈S) :
      (moebius d:ℝ)*moebius e/Nat.lcm d e=∑ g∈S,(g.totient:ℝ)*a g d*a g e := by
    let k := Nat.gcd d e
    have hd0 := (mem_Icc.mp hd).1
    have he0 := (mem_Icc.mp he).1
    have hk : 0<k := Nat.gcd_pos_of_pos_left _ hd0
    have hset : S.filter (fun g => g∣k)=k.divisors := by
      ext g
      simp only [S,mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hk.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hk,
        (Nat.le_of_dvd hd0 (h.1.trans (Nat.gcd_dvd_left ..))).trans (mem_Icc.mp hd).2⟩,h.1⟩⟩
    have h₁ : (∑ g∈S,if g∣k then (g.totient:ℝ) else 0)=(k:ℝ) := by
      rw [←sum_filter,hset]; exact_mod_cast Nat.sum_totient k
    have h₂ : (k:ℝ)*Nat.lcm d e=(d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
    have hL : (0:ℝ)<Nat.lcm d e := Nat.cast_pos.mpr (Nat.lcm_pos hd0 he0)
    have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd0
    have he' : (0:ℝ)<e := Nat.cast_pos.mpr he0
    calc
      _ = (k:ℝ)*((moebius d:ℝ)/d)*((moebius e:ℝ)/e) := by field_simp; linear_combination -(moebius d:ℝ)*(moebius e:ℝ)*h₂
      _ = _ := by
        rw [←h₁,sum_mul,sum_mul]
        apply sum_congr rfl fun g _ => ?_
        by_cases hdg : g∣d <;> by_cases heg : g∣e <;> simp [a,k,Nat.dvd_gcd_iff,hdg,heg]
  unfold mobiusDensity
  rw [sum_congr rfl (fun d hd => sum_congr rfl (row d hd))]
  conv_lhs => enter [2,d]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl fun g _ => ?_
  change (∑ d∈S,∑ e∈S,(g.totient:ℝ)*a g d*a g e)=(g.totient:ℝ)*(∑ d∈S,a g d)^2
  simp only [sq,mul_sum,sum_mul,mul_assoc]; exact sum_comm

theorem mobius_density_bound (R : ℕ) : 0 ≤ mobiusDensity R ∧ mobiusDensity R ≤ 4*harmonicPrefix R := by
  rw [mobius_density_diagonal]
  constructor
  · positivity
  · rw [harmonicPrefix,mul_sum]
    apply sum_le_sum fun g hg => ?_
    have hg0 := (mem_Icc.mp hg).1
    have hgr : (0:ℝ)<g := Nat.cast_pos.mpr hg0
    have hs := pow_le_pow_left₀ (abs_nonneg _) (mobius_multiple_weight_bound R hg0) 2
    rw [sq_abs] at hs
    apply (mul_le_mul (Nat.cast_le.mpr (Nat.totient_le g)) hs (sq_nonneg _) hgr.le).trans_eq
    field_simp; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.mobius_multiple_weight_bound
#print axioms LiLiuRemoteSelberg.mobius_density_diagonal
#print axioms LiLiuRemoteSelberg.mobius_density_bound

import RemoteLowPairMass
import RemoteSelbergShortNorm

noncomputable section
open Finset ConditionalGoldbach ArithmeticFunction

namespace LiLiuRemoteSelberg

private theorem power_weight {p : ℕ} (hp : p.Prime) (j : ℕ) :
    lowAmplitude (p^(j+2)) ≤ (mangoldt p/p)*(3/4 : ℝ)^j := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  let x := Real.sqrt p
  have hx : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hsq : x^2 = p := Real.sq_sqrt (by positivity)
  have hq : x⁻¹ ≤ 3/4 := by
    rw [← one_div,div_le_iff₀ hx]
    nlinarith only [hsq,hp2,hx,sq_nonneg (x-4/3)]
  have hs (k : ℕ) : Real.sqrt ((p:ℝ)^k) = x^k := by
    rw [← Real.sqrt_sq (pow_nonneg hx.le k)]
    congr 1
    rw [← pow_mul, mul_comm k 2,pow_mul,hsq]
  unfold lowAmplitude mangoldt
  rw [vonMangoldt_apply_pow (by omega : j+2≠0),Nat.cast_pow,hs,pow_add,hsq]
  calc
    _ = ((vonMangoldt p)/p)*(x⁻¹)^j := by rw [inv_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hx.le) hq j)
      (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))

/-- Summing all exponents at each prime gives a bound linear in log X. -/
theorem low_prime_power_weight_le_log (X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), lowAmplitude n) ≤ 8*Real.log X := by
  classical
  let P := (Icc 1 X).filter Nat.Prime
  let J := range (X+1)
  let T := ((Icc 1 X).filter (fun n => ¬n.Prime)).filter IsPrimePow
  let f (u : ℕ × ℕ) := u.1^(u.2+2)
  have hfirst : (∑ n ∈ (Icc 1 X).filter (fun n => ¬n.Prime), lowAmplitude n) =
      ∑ n ∈ T, lowAmplitude n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn h
    have hpow : ¬IsPrimePow n := fun hpow => h (mem_filter.mpr ⟨hn,hpow⟩)
    simp [lowAmplitude,mangoldt,vonMangoldt_eq_zero_iff.mpr hpow]
  have hsub : T ⊆ (P ×ˢ J).image f := by
    intro n hn
    obtain ⟨hn,hpow⟩ := mem_filter.mp hn
    obtain ⟨hn,hprime⟩ := mem_filter.mp hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have hk2 : 2 ≤ k := by
      by_contra! h
      have he : k=1 := by omega
      exact hprime (by simpa [he] using hp)
    have hpX : p^k ≤ X := (mem_Icc.mp hn).2
    have hple : p ≤ p^k := Nat.le_self_pow hk.ne' p
    have hkX : k < p^k := Nat.lt_pow_self hp.one_lt
    apply mem_image.mpr
    refine ⟨(p,k-2),mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hple.trans hpX⟩,hp⟩,
      mem_range.mpr (by omega)⟩,?_⟩
    simp [f,Nat.sub_add_cancel hk2]
  have hg : (∑ j ∈ J, (3/4 : ℝ)^j) ≤ 4 := by
    have hh := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ)<1)
    exact ((hh.summable.sum_le_tsum J (fun j _ => pow_nonneg (by norm_num) j)).trans_eq
      hh.tsum_eq).trans_eq (by norm_num)
  rw [hfirst]
  calc
    _ ≤ ∑ n ∈ (P ×ˢ J).image f, lowAmplitude n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => lowAmplitude_nonneg n)
    _ ≤ ∑ u ∈ P ×ˢ J, lowAmplitude (f u) := sum_image_le_of_nonneg (fun n _ => lowAmplitude_nonneg n)
    _ = ∑ p ∈ P, ∑ j ∈ J, lowAmplitude (p^(j+2)) := sum_product _ _ _
    _ ≤ ∑ p ∈ P, (mangoldt p/p)*4 := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ j ∈ J, (mangoldt p/p)*(3/4:ℝ)^j := sum_le_sum fun j _ =>
          power_weight (mem_filter.mp hp).2 j
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ = (∑ p ∈ P, mangoldt p/p)*4 := (sum_mul ..).symm
    _ ≤ _ := by
      have hh := LiLiuRemoteShortGram.mangoldt_harmonic_le hX P
        (fun p hp => mem_Icc.mp (mem_filter.mp hp).1)
      linarith only [hh]

theorem low_prime_power_weight_le_log_sq (X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), lowAmplitude n) ≤ 8*(1+Real.log X)^2 := by
  nlinarith only [low_prime_power_weight_le_log X hX, Real.log_natCast_nonneg X, sq_nonneg (Real.log X)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_prime_power_weight_le_log
#print axioms LiLiuRemoteSelberg.low_prime_power_weight_le_log_sq

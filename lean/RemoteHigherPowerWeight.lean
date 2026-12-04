import RemoteLowPairMass
import ConditionalGoldbach.Proofs.SpectralDiagonalBound

noncomputable section
open Finset ConditionalGoldbach ArithmeticFunction

namespace LiLiuRemoteSelberg

attribute [local instance] Classical.propDecidable

private def cubeWeight (p : ℕ) : ℝ := mangoldt p / (p : ℝ)^(1 + (1/2 : ℝ))

private theorem cubeWeight_nonneg (p : ℕ) : 0 ≤ cubeWeight p :=
  div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)

private theorem cubeWeight_sum_le (P : Finset ℕ) :
    ∑ p ∈ P, cubeWeight p ≤ 3 * (Real.log 4 + 4) := by
  have hm := mangoldt_positive_series_bound (1/2) (by norm_num)
  have hs : Summable cubeWeight := (summable_nat_add_iff 1).mp hm.1
  calc
    _ ≤ ∑' n, cubeWeight n := hs.sum_le_tsum P (fun n _ => cubeWeight_nonneg n)
    _ = ∑' n, cubeWeight (n+1) := by rw [hs.tsum_eq_zero_add]; simp [cubeWeight, mangoldt]
    _ ≤ _ := by dsimp [cubeWeight]; linarith only [hm.2]

private theorem power_from_cube {p : ℕ} (hp : p.Prime) (j : ℕ) :
    lowAmplitude (p^(j+3)) ≤ cubeWeight p * (3/4 : ℝ)^j := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  let x := Real.sqrt p
  have hx : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hsq : x^2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  have hq : x⁻¹ ≤ 3/4 := by
    rw [← one_div, div_le_iff₀ hx]
    nlinarith only [hsq, hp2, hx, sq_nonneg (x-4/3)]
  have hs (k : ℕ) : Real.sqrt ((p:ℝ)^k) = x^k := by
    rw [← Real.sqrt_sq (pow_nonneg hx.le k)]
    congr 1
    rw [← pow_mul, mul_comm k 2, pow_mul, hsq]
  have hc : (p : ℝ)^(1 + (1/2:ℝ)) = x^3 := by
    dsimp [x]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  unfold lowAmplitude cubeWeight mangoldt
  rw [vonMangoldt_apply_pow (by omega : j+3 ≠ 0), Nat.cast_pow, hs, pow_add, hc]
  calc
    _ = (vonMangoldt p / x^3)*(x⁻¹)^j := by rw [inv_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hx.le) hq j)
      (div_nonneg vonMangoldt_nonneg (pow_nonneg hx.le _))

/-- All prime powers of exponent at least three have uniformly bounded total amplitude. -/
theorem higher_power_weight_le (X : ℕ) :
    (∑ n ∈ (Icc 1 X).filter (fun n => ¬n.Prime ∧ ¬∃ p : ℕ, p.Prime ∧ p^2 = n),
      lowAmplitude n) ≤ 12 * (Real.log 4 + 4) := by
  classical
  let P := (Icc 1 X).filter Nat.Prime
  let J := range (X+1)
  let S := (Icc 1 X).filter (fun n => ¬n.Prime ∧ ¬∃ p : ℕ, p.Prime ∧ p^2 = n)
  let T := S.filter IsPrimePow
  let f (u : ℕ × ℕ) := u.1^(u.2+3)
  change (∑ n ∈ S, lowAmplitude n) ≤ _
  have hfirst : (∑ n ∈ S, lowAmplitude n) = ∑ n ∈ T, lowAmplitude n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn h
    have hpow : ¬IsPrimePow n := fun hpow => h (mem_filter.mpr ⟨hn,hpow⟩)
    simp [lowAmplitude, mangoldt, vonMangoldt_eq_zero_iff.mpr hpow]
  have hsub : T ⊆ (P ×ˢ J).image f := by
    intro n hn
    obtain ⟨hn,hpow⟩ := mem_filter.mp hn
    obtain ⟨hn,hex⟩ := mem_filter.mp hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have hk3 : 3 ≤ k := by
      by_contra! h
      rcases (show k = 1 ∨ k = 2 by omega) with h1 | h2
      · exact hex.1 (by simpa [h1] using hp)
      · exact hex.2 ⟨p, hp, by rw [h2]⟩
    have hpX : p^k ≤ X := (mem_Icc.mp hn).2
    have hple : p ≤ p^k := Nat.le_self_pow hk.ne' p
    have hkX : k < p^k := Nat.lt_pow_self hp.one_lt
    apply mem_image.mpr
    refine ⟨(p,k-3), mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hple.trans hpX⟩,hp⟩,
      mem_range.mpr (by omega)⟩, ?_⟩
    simp [f, Nat.sub_add_cancel hk3]
  have hg : (∑ j ∈ J, (3/4 : ℝ)^j) ≤ 4 := by
    have hh := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ)<1)
    exact ((hh.summable.sum_le_tsum J (fun j _ => pow_nonneg (by norm_num) j)).trans_eq
      hh.tsum_eq).trans_eq (by norm_num)
  rw [hfirst]
  calc
    _ ≤ ∑ n ∈ (P ×ˢ J).image f, lowAmplitude n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => lowAmplitude_nonneg n)
    _ ≤ ∑ u ∈ P ×ˢ J, lowAmplitude (f u) :=
      sum_image_le_of_nonneg (fun n _ => lowAmplitude_nonneg n)
    _ = ∑ p ∈ P, ∑ j ∈ J, lowAmplitude (p^(j+3)) := sum_product _ _ _
    _ ≤ ∑ p ∈ P, cubeWeight p * 4 := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ j ∈ J, cubeWeight p * (3/4:ℝ)^j := sum_le_sum fun j _ =>
          power_from_cube (mem_filter.mp hp).2 j
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hg (cubeWeight_nonneg p)
    _ = (∑ p ∈ P, cubeWeight p) * 4 := (sum_mul ..).symm
    _ ≤ _ := by linarith only [cubeWeight_sum_le P]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.higher_power_weight_le

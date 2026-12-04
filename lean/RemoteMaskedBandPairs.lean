import RemotePrimeRatioExpansion
import RemoteLowPrimeMass

open Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Pairs with either endpoint in a prescribed set inherit its coefficient saving,
uniformly over complex weights of norm at most one. -/
theorem masked_band_pair_mass {r M : ℕ} {X B L : ℝ} (hX : 1 < X) (hM : 1 ≤ M)
    (s : Fin r → ℂ) (hs : ∀ j, 0 ≤ (s j).re) (z : EuclideanSpace ℂ (Fin r))
    (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℕ → ℂ)
    (hw : ∀ n ∈ Icc 1 M, ∀ m ∈ Icc 1 M, ‖w n m‖ ≤ 1)
    (hlocal : ∀ n ∈ Icc 1 M, P n → ‖longResidueCoeff X s z n‖ ≤
      2*(r : ℝ)*Real.exp (-B*L)*lowAmplitude n*‖z‖) :
    let f := longResidueCoeff X s z
    ‖∑ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M, if P n ∨ P m then w n m * f n * conj (f m) else 0‖ ≤
      8*(Real.log 4+4)^2*(r : ℝ)^2*Real.exp (-B*L)*M*‖z‖^2 := by
  intro f
  let S := Icc 1 M
  let H := (r : ℝ)*‖z‖
  let E := Real.exp (-B*L)
  let V := 2*E*H^2
  have hamp (n : ℕ) : 0 ≤ lowAmplitude n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hg (n : ℕ) : ‖f n‖ ≤ H*lowAmplitude n := by
    rw [show f n = _ from synthesis_column X s z n]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j : Fin r, ‖z‖ * lowAmplitude n := by
        apply sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul (PiLp.norm_apply_le z j) (longColumnCoeff_norm_le hX (hs j) n)
          (norm_nonneg _) (norm_nonneg z)
      _ = _ := by simp [H, mul_assoc]
  have hp (n : ℕ) (hn : n ∈ S) (h : P n) : ‖f n‖ ≤ (2*E*H)*lowAmplitude n :=
    (hlocal n hn h).trans_eq (by dsimp only [H,E]; ring)
  have hpair (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ S) :
      ‖if P n ∨ P m then w n m * f n * conj (f m) else 0‖ ≤
        V*(lowAmplitude n*lowAmplitude m) := by
    split
    · rename_i hit
      rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
      apply (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hw n hn m hm)).trans
      rcases hit with hnP | hmP
      · exact (mul_le_mul (hp n hn hnP) (hg m) (norm_nonneg _)
          (by positivity [hamp n])).trans_eq (by dsimp [V]; ring)
      · exact (mul_le_mul (hg n) (hp m hm hmP) (norm_nonneg _)
          (mul_nonneg hH (hamp n))).trans_eq (by dsimp [V]; ring)
    · exact norm_zero.trans_le (mul_nonneg hV (mul_nonneg (hamp n) (hamp m)))
  have hsum : (∑ n ∈ S, lowAmplitude n) ≤ 2*(Real.log 4+4)*Real.sqrt M :=
    mangoldt_sqrt_prefix_le M hM
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, V*(lowAmplitude n*lowAmplitude m) :=
      (norm_sum_le ..).trans (sum_le_sum fun n hn => (norm_sum_le ..).trans
        (sum_le_sum fun m hm => hpair n hn m hm))
    _ = V*(∑ n ∈ S, lowAmplitude n)^2 := by simp only [sq, mul_sum, sum_mul]; exact sum_comm
    _ ≤ V*(2*(Real.log 4+4)*Real.sqrt M)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun n _ => hamp n) hsum 2) hV
    _ = _ := by dsimp only [V,E,H]; simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.masked_band_pair_mass

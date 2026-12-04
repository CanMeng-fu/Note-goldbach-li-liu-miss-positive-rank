import RemoteReflectedShiftSums
import RemoteLowSieveBlocks

noncomputable section
open Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def primeFlag (n : ℕ) : ℝ := if n.Prime then 1 else 0

def pureShiftImbalance (N M A : ℕ) (f F : ℕ → ℂ) (W : ℕ → ℕ → ℝ) : ℂ :=
  ∑ p ∈ shortShiftPrimes N A, ∑ j ∈ Icc 1 (M+1),
    f p*((W p (j*N+p)*(primeFlag (j*N+p)-primeFlag (j*N-p)):ℝ):ℂ)*conj (F (j*N))

theorem prime_indicator_variation_error {N M A : ℕ} (_hshort : 2*A<N) {C : ℝ} (hC : 0≤C)
    (f F : ℕ → ℂ) (w W : ℕ → ℕ → ℝ)
    (hweight : ∀ p ∈ shortShiftPrimes N A, ∀ j ∈ Icc 1 (M+1), ∀ q : ℕ,
      q=j*N+p ∨ q=j*N-p → shiftEndpointWeight N M w p q = primeFlag q * W p q)
    (hvariation : ∀ p ∈ shortShiftPrimes N A,
      (∑ j ∈ Icc 1 (M+1), |W p (j*N+p)-W p (j*N-p)|) ≤ 2)
    (hcoeff : ∀ p ∈ shortShiftPrimes N A, ∀ j ∈ Icc 1 (M+1),
      ‖f p‖*‖F (j*N)‖ ≤ C*(Real.sqrt p)⁻¹) :
    ‖shortImbalance N M A f F w - pureShiftImbalance N M A f F W‖ ≤ 4*C*Real.sqrt A := by
  let Δ (p j : ℕ) := W p (j*N+p)-W p (j*N-p)
  let R (p j : ℕ) : ℂ := (f p*conj (F (j*N))) *
    (primeFlag (j*N-p) : ℂ) * (Δ p j : ℂ)
  have hdiff : shortImbalance N M A f F w - pureShiftImbalance N M A f F W =
      ∑ p ∈ shortShiftPrimes N A, ∑ j ∈ Icc 1 (M+1), R p j := by
    simp only [shortImbalance,pureShiftImbalance,←sum_sub_distrib]
    refine sum_congr rfl fun p hp => sum_congr rfl fun j hj => ?_
    rw [hweight p hp j hj _ (Or.inl rfl),hweight p hp j hj _ (Or.inr rfl)]
    simp only [R,Δ,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  have hflag (n : ℕ) : |primeFlag n| ≤ 1 := by
    unfold primeFlag
    split <;> norm_num
  have hrow (p : ℕ) (hp : p ∈ shortShiftPrimes N A) :
      ‖∑ j ∈ Icc 1 (M+1), R p j‖ ≤ 2*C*(Real.sqrt p)⁻¹ := by
    calc
      _ ≤ ∑ j ∈ Icc 1 (M+1), C*(Real.sqrt p)⁻¹ * |Δ p j| := by
        apply (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
        simp only [R,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (hflag _)).trans (hcoeff p hp j hj)
      _ = (C*(Real.sqrt p)⁻¹) * (∑ j ∈ Icc 1 (M+1), |Δ p j|) := (mul_sum ..).symm
      _ ≤ (C*(Real.sqrt p)⁻¹)*2 := mul_le_mul_of_nonneg_left (hvariation p hp) (by positivity)
      _ = _ := by ring
  have hsum : (∑ p ∈ shortShiftPrimes N A, (Real.sqrt p)⁻¹) ≤ 2*Real.sqrt A := by
    apply le_trans _ (inv_sqrt_prefix A)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  rw [hdiff]
  calc
    _ ≤ ∑ p ∈ shortShiftPrimes N A, 2*C*(Real.sqrt p)⁻¹ :=
      (norm_sum_le ..).trans (sum_le_sum hrow)
    _ = (2*C)*(∑ p ∈ shortShiftPrimes N A, (Real.sqrt p)⁻¹) := (mul_sum ..).symm
    _ ≤ (2*C)*(2*Real.sqrt A) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prime_indicator_variation_error

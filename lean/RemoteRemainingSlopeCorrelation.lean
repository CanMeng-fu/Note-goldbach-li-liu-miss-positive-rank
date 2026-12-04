import RemoteImbalanceDeterminantMass
import RemoteBoxCorrelation
import RemoteBoxFactorBound

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def remainingSlopeCorrelation (S : Finset (ℕ×ℕ)) (b : ℕ×ℕ → ℂ) (N T : ℕ)
    (γ d : ℝ) (n m : ℕ) : ℂ :=
  ∑ i ∈ S, ∑ j ∈ S,
    if (0 < abs (imbalanceFreq N i - imbalanceFreq N j) ∧
        abs (imbalanceFreq N i - imbalanceFreq N j) < γ) ∧ (T : ℤ) < abs (slopeDet i j) then
      b i * conj (b j) * (boxFactor d n (imbalanceFreq N i - imbalanceFreq N j))^m
    else 0

theorem remaining_slope_correlation_error (S : Finset (ℕ×ℕ)) (b : ℕ×ℕ → ℂ)
    (N T : ℕ) (γ d : ℝ) (n m : ℕ) (hγ : γ ≤ Real.log 2) :
    ‖nearBoxCorrelation S b (imbalanceFreq N) γ d n m - remainingSlopeCorrelation S b N T γ d n m‖ ≤
      ∑ i ∈ S, ∑ j ∈ S, if smallSlopePair N T i j then ‖b i‖*‖b j‖ else 0 := by
  rw [nearBoxCorrelation, remainingSlopeCorrelation, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_))
  let Δ := imbalanceFreq N i - imbalanceFreq N j
  change ‖(if 0 < abs Δ ∧ abs Δ < γ then _ else 0) -
      (if (0 < abs Δ ∧ abs Δ < γ) ∧ (T : ℤ) < abs (slopeDet i j) then _ else 0)‖ ≤ _
  have hnon : 0 ≤ (if smallSlopePair N T i j then ‖b i‖*‖b j‖ else 0) := by
    split <;> positivity
  by_cases hnear : 0 < abs Δ ∧ abs Δ < γ
  · by_cases hlarge : (T : ℤ) < abs (slopeDet i j)
    · simpa only [hnear, hlarge, and_self, ite_true, sub_self, norm_zero] using hnon
    · have hs : smallSlopePair N T i j := ⟨hnear.2.trans_le hγ, le_of_not_gt hlarge⟩
      simp only [ite_eq_left hnear, hlarge, and_false, ite_false, sub_zero, ite_eq_left hs, norm_mul,
        Complex.norm_conj, norm_pow]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (pow_le_one₀ (norm_nonneg _) (boxFactor_norm_le_one d n _))
  · simpa only [hnear, false_and, ite_false, sub_self, norm_zero] using hnon

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.remaining_slope_correlation_error

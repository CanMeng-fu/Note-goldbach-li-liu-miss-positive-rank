import RemoteRemainingSlopeCorrelation
import RemoteNeighboringShifts

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def spacedSlopeCorrelation (S : Finset (ℕ×ℕ)) (b : ℕ×ℕ → ℂ) (N T : ℕ)
    (γ d : ℝ) (n m : ℕ) : ℂ :=
  ∑ i∈S, ∑ j∈S, if ((0<abs (imbalanceFreq N i-imbalanceFreq N j) ∧
    abs (imbalanceFreq N i-imbalanceFreq N j)<γ) ∧ (T:ℤ)<abs (slopeDet i j)) ∧
    (¬neighboringShifts T i j ∧ ¬neighboringShifts T j i) then
      b i * conj (b j) * (boxFactor d n (imbalanceFreq N i-imbalanceFreq N j))^m else 0

theorem spaced_slope_correlation_error (S : Finset (ℕ×ℕ)) (b : ℕ×ℕ → ℂ)
    (N T : ℕ) (γ d : ℝ) (n m : ℕ) (hγ : γ≤Real.log 2) :
    ‖remainingSlopeCorrelation S b N T γ d n m - spacedSlopeCorrelation S b N T γ d n m‖ ≤
      2*(∑ i∈S, ∑ j∈S, if abs (imbalanceFreq N i-imbalanceFreq N j)<Real.log 2 ∧ neighboringShifts T i j
        then ‖b i‖*‖b j‖ else 0) := by
  let Δ (i j : ℕ×ℕ) := imbalanceFreq N i-imbalanceFreq N j
  let P (i j : ℕ×ℕ) := (0<abs (Δ i j) ∧ abs (Δ i j)<γ) ∧ (T:ℤ)<abs (slopeDet i j)
  let F (i j : ℕ×ℕ) := b i*conj (b j)*(boxFactor d n (Δ i j))^m
  let H (i j : ℕ×ℕ) := if abs (Δ i j)<Real.log 2 ∧ neighboringShifts T i j then ‖b i‖*‖b j‖ else 0
  have hH (i j : ℕ×ℕ) : 0≤H i j := by dsimp only [H]; split <;> positivity
  have hF (i j : ℕ×ℕ) : ‖F i j‖≤‖b i‖*‖b j‖ := by
    dsimp only [F]
    rw [norm_mul,norm_mul,norm_conj,norm_pow]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (pow_le_one₀ (norm_nonneg _) (boxFactor_norm_le_one ..))
  have hcell (i j : ℕ×ℕ) :
      ‖(if P i j then F i j else 0) -
        (if P i j ∧ (¬neighboringShifts T i j ∧ ¬neighboringShifts T j i) then F i j else 0)‖≤H i j+H j i := by
    by_cases hp : P i j
    · have hg := hp.1.2.trans_le hγ
      by_cases h₁ : neighboringShifts T i j
      · have he : H i j=‖b i‖*‖b j‖ := ite_eq_left (And.intro hg h₁)
        simp only [hp,h₁,not_true_eq_false,false_and,true_and,ite_true,ite_false,sub_zero,he]
        exact (hF i j).trans (le_add_of_nonneg_right (hH j i))
      by_cases h₂ : neighboringShifts T j i
      · have hg' : abs (Δ j i)<Real.log 2 := by
          change abs (imbalanceFreq N j-imbalanceFreq N i)<_
          rw [abs_sub_comm]
          exact hg
        have he : H j i=‖b j‖*‖b i‖ := ite_eq_left (And.intro hg' h₂)
        simp only [hp,h₂,not_true_eq_false,and_false,ite_true,ite_false,sub_zero,he]
        exact (hF i j).trans ((mul_comm ..).le.trans (le_add_of_nonneg_left (hH i j)))
      · simpa [hp,h₁,h₂] using add_nonneg (hH i j) (hH j i)
    · simpa [hp] using add_nonneg (hH i j) (hH j i)
  rw [remainingSlopeCorrelation,spacedSlopeCorrelation,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  apply ((norm_sum_le ..).trans (sum_le_sum fun i _ => (norm_sum_le ..).trans
    (sum_le_sum fun j _ => hcell i j))).trans
  change _ ≤ 2*(∑ i∈S, ∑ j∈S, H i j)
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j => H j i)]
  exact le_of_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.spaced_slope_correlation_error

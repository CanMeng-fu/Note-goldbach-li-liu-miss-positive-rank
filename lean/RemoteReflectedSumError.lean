import RemoteReflectedShiftSums
import RemoteShiftGradientMass

open Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

theorem reflected_sum_error {N M A : ℕ} (hN : 0<N) {C : ℝ} (hC : 0≤C)
    (f F : ℕ → ℂ) (w : ℕ → ℕ → ℝ)
    (hpoint : ∀ p ∈ shortShiftPrimes N A, ∀ j ∈ Icc 1 (M+1), ∀ q : ℕ,
      q=j*N+p ∨ q=j*N-p →
        ‖f p * (shiftEndpointWeight N M w p q : ℂ) * (conj (f q) - conj (F (j*N)))‖ ≤
          C * (Real.sqrt p / ((j*N:ℕ):ℝ)^(3/2:ℝ))) :
    ‖shortActualShifts N M A f w - shortImbalance N M A f F w‖ ≤
      8*C*((A:ℝ)/N)^(3/2:ℝ) := by
  let E (p j q : ℕ) := f p * (shiftEndpointWeight N M w p q : ℂ) *
    (conj (f q) - conj (F (j*N)))
  let g (p j : ℕ) := Real.sqrt p / ((j*N:ℕ):ℝ)^(3/2:ℝ)
  have hsplit : shortActualShifts N M A f w - shortImbalance N M A f F w =
      ∑ p ∈ shortShiftPrimes N A, ∑ j ∈ Icc 1 (M+1), (E p j (j*N+p) - E p j (j*N-p)) := by
    simp only [shortActualShifts,shortImbalance,←sum_sub_distrib,Complex.ofReal_sub]
    exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by dsimp only [E]; ring
  have hrow (p : ℕ) (hp : p ∈ shortShiftPrimes N A) (j : ℕ) (hj : j ∈ Icc 1 (M+1)) :
      ‖E p j (j*N+p) - E p j (j*N-p)‖ ≤ 2*C*g p j := by
    calc
      _ ≤ ‖E p j (j*N+p)‖ + ‖E p j (j*N-p)‖ := norm_sub_le .. 
      _ ≤ C*g p j + C*g p j := add_le_add
        (hpoint p hp j hj _ (Or.inl rfl)) (hpoint p hp j hj _ (Or.inr rfl))
      _ = _ := by ring
  have hsum :
      (∑ p ∈ shortShiftPrimes N A, ∑ j ∈ Icc 1 (M+1), g p j) ≤ 4*((A:ℝ)/N)^(3/2:ℝ) := by
    apply le_trans _ (shift_gradient_mass_le A (M+1) hN)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro p _ _
    exact sum_nonneg fun j _ => div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [hsplit]
  calc
    _ ≤ ∑ p ∈ shortShiftPrimes N A, ∑ j ∈ Icc 1 (M+1), 2*C*g p j :=
      (norm_sum_le ..).trans (sum_le_sum fun p hp => (norm_sum_le ..).trans (sum_le_sum (hrow p hp)))
    _ = 2*C*(∑ p ∈ shortShiftPrimes N A, ∑ j ∈ Icc 1 (M+1), g p j) := by simp only [mul_sum]
    _ ≤ 2*C*(4*((A:ℝ)/N)^(3/2:ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_sum_error

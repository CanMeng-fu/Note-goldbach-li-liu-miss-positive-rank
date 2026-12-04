import RemotePrimeImbalanceTransfer
import RemoteBinomialHeight

noncomputable section
open Finset Complex ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def translatedPrimeImbalance {r : ℕ} (N M A : ℕ) (X σ : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ) (v : ℝ) : ℂ :=
  pureShiftImbalance N M A (longResidueCoeff X (fun j => line σ (t j + v)) z)
    (smoothPrimeRow X σ (fun j => t j + v) z) W

def imbalanceHeightCoeff {r : ℕ} (N : ℕ) (X σ : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ) (p j : ℕ) : ℂ :=
  longResidueCoeff X (fun k => line σ (t k)) z p *
    ((W p (j*N+p) * (primeFlag (j*N+p) - primeFlag (j*N-p)) : ℝ) : ℂ) *
    conj (smoothPrimeRow X σ t z (j*N))

theorem imbalance_height_expansion {r : ℕ} (N M A : ℕ) (X σ : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ) (v : ℝ) :
    translatedPrimeImbalance N M A X σ t z W v =
      ∑ e ∈ shortShiftPrimes N A ×ˢ Icc 1 (M+1), imbalanceHeightCoeff N X σ t z W e.1 e.2 *
        Complex.exp (I * (((Real.log (e.2*N : ℕ) - Real.log e.1)*v : ℝ) : ℂ)) := by
  let phase (n : ℕ) := Complex.exp (I * ((-v * Real.log n : ℝ) : ℂ))
  have shift (n : ℕ) : smoothPrimeRow X σ (fun k => t k + v) z n =
      smoothPrimeRow X σ t z n * phase n := by
    unfold smoothPrimeRow
    rw [mul_assoc _ _ (phase n), sum_mul]
    apply congrArg (_ * ·)
    apply sum_congr rfl
    intro k _
    rw [mul_assoc]
    apply congrArg (z k * ·)
    rw [show -(t k+v) * Real.log n = -t k * Real.log n + -v * Real.log n by ring]
    simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]
  have phases (p n : ℕ) : phase p * conj (phase n) =
      Complex.exp (I * (((Real.log n - Real.log p)*v : ℝ) : ℂ)) := by
    simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [translatedPrimeImbalance, pureShiftImbalance, sum_product]
  apply sum_congr rfl
  intro p hp
  have hprime : p.Prime := (mem_filter.mp hp).2.1.1
  have hlong : longResidueCoeff X (fun k => line σ (t k + v)) z p =
      longResidueCoeff X (fun k => line σ (t k)) z p * phase p := by
    rw [longResidueCoeff_eq_smoothPrimeRow X σ _ z hprime,
      longResidueCoeff_eq_smoothPrimeRow X σ t z hprime,shift]
  apply sum_congr rfl
  intro j _
  simp only [imbalanceHeightCoeff, hlong, shift, map_mul, ←phases]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.imbalance_height_expansion

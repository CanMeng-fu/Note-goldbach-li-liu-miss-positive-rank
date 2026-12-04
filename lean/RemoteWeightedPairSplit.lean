import RemoteLargePrimeEnergy

noncomputable section
open ConditionalGoldbach Complex Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def weightedPrimeGram {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ) : ℂ :=
  let X := Real.exp (D * Real.log N)
  let S := (range (⌊X⌋₊ + 1)).filter (largePrimeAt N)
  let f := longResidueCoeff X s z
  ∑ p ∈ S, ∑ q ∈ S, (f p * conj (f q) * residueSign N p q) * (w p q : ℂ)

def weightedPrimeOff {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ) : ℝ :=
  let X := Real.exp (D * Real.log N)
  let S := (range (⌊X⌋₊ + 1)).filter (largePrimeAt N)
  let f := longResidueCoeff X s z
  ∑ p ∈ S, ∑ q ∈ S, if p ≠ q then (f p * conj (f q) * residueSign N p q).re * w p q else 0

def weightedPrimeDiag {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ) : ℝ :=
  let X := Real.exp (D * Real.log N)
  let S := (range (⌊X⌋₊ + 1)).filter (largePrimeAt N)
  let f := longResidueCoeff X s z
  ∑ p ∈ S, if p.Coprime N then ‖f p‖^2 * w p p else 0

theorem weightedPrimeGram_re {N r : ℕ} [NeZero N] (_he : Even N) (hN : 4 ≤ N)
    (D : ℝ) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ) :
    (weightedPrimeGram N D s z w).re = weightedPrimeOff N D s z w + weightedPrimeDiag N D s z w := by
  let X := Real.exp (D * Real.log N)
  let S := (range (⌊X⌋₊ + 1)).filter (largePrimeAt N)
  let f := longResidueCoeff X s z
  let row (p q : ℕ) := (f p * conj (f q) * residueSign N p q).re * w p q
  let diag (p : ℕ) := if p.Coprime N then ‖f p‖^2 * w p p else 0
  have hd (p : ℕ) : row p p = diag p := by
    have hh : (f p * conj (f p) * residueSign N p p).re =
        if p.Coprime N then ‖f p‖^2 else 0 := by
      simpa using residue_split_diagonal hN 0 {p} f
    simp only [row, diag, hh]
    split_ifs <;> simp
  change (∑ p ∈ S, ∑ q ∈ S, (f p * conj (f q) * residueSign N p q) * (w p q : ℂ)).re =
    (∑ p ∈ S, ∑ q ∈ S, if p ≠ q then row p q else 0) + ∑ p ∈ S, diag p
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [← show (∑ q ∈ S, if q = p then diag p else 0) = diag p by simp [hp], ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  change row p q = (if p ≠ q then row p q else 0) + (if q = p then diag p else 0)
  by_cases h : p = q
  · subst q
    simp [hd]
  · simp [h, Ne.symm h]

theorem weightedPrimeOff_one {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) :
    weightedPrimeOff N D s z (fun _ _ => 1) = largePrimeFarOffDiagonal N 0 D s z := by
  simp only [weightedPrimeOff, largePrimeFarOffDiagonal, sum_filter, mul_one, zero_mul]
  apply sum_congr rfl
  intro p _
  by_cases hp : largePrimeAt N p
  · simp only [hp, ite_true, true_and, hp.1.pos, true_or, and_true]
    apply sum_congr rfl
    intro q _
    by_cases hq : largePrimeAt N q <;> simp [hq]
  · simp [hp]

theorem weightedPrimeOff_add {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (w v : ℕ → ℕ → ℝ) :
    weightedPrimeOff N D s z (fun p q => w p q + v p q) =
      weightedPrimeOff N D s z w + weightedPrimeOff N D s z v := by
  simp only [weightedPrimeOff, ← sum_add_distrib]
  apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p ≠ q <;> simp [h, mul_add]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.weightedPrimeGram_re
#print axioms LiLiuRemoteSelberg.weightedPrimeOff_one
#print axioms LiLiuRemoteSelberg.weightedPrimeOff_add

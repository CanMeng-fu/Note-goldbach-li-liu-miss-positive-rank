import RemoteRieszKernelLimit
import ConditionalGoldbach.Proofs.Characters
import FuDilatedDiscrepancy

noncomputable section
open ConditionalGoldbach Finset LiLiuRemotePole
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteRiesz

/-- The odd-character Gram pairing uses a positive diagonal congruence and a
negative reflected congruence, both restricted to units modulo N. -/
theorem odd_character_gram_residues (N : ℕ) [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (S : Finset ℕ) (c d : ℕ → ℂ) :
    (2/(N.totient : ℂ)) * ∑ χ ∈ oddCharacters N,
      (∑ n ∈ S, c n * χ n) * conj (∑ m ∈ S, d m * χ m) =
      ∑ n ∈ S, ∑ m ∈ S, c n * conj (d m) * residueSign N n m := by
  classical
  have expand (χ : Character N) :
      (∑ n ∈ S, c n * χ n) * conj (∑ m ∈ S, d m * χ m) =
        ∑ n ∈ S, ∑ m ∈ S, (c n * conj (d m)) * (χ n * conj (χ m)) := by
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    ring
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [sum_comm (s := oddCharacters N) (t := S)]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  calc
    _ = (c n * conj (d m)) * ((2/(N.totient : ℂ)) *
          ∑ χ ∈ oddCharacters N, χ n * conj (χ m)) := by
      simp only [mul_sum]
      exact sum_congr rfl fun χ _ => by ring
    _ = _ := by rw [lemma_3_1_odd_orthogonality N he hN]; rfl

/-- Unnormalized positive-sign coefficient. The minus sign in each logarithmic
derivative cancels when two such polynomials are paired. -/
def rieszCoeff (X : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (mangoldt n : ℂ) / (n : ℂ)^(1/2+s) * rieszWeight ((n : ℝ)/X)

private theorem finiteLog_eq_sum {N : ℕ} (χ : Character N) (s : ℂ) (X : ℝ) :
    finiteLog χ s X = -(∑ n ∈ range (⌊X⌋₊+1), rieszCoeff X s n * χ n) / rieszWeight (1/X) := by
  rw [finiteLog, primePolynomial, sum_range_succ']
  have h₀ : rieszCoeff X s 0 = 0 := by simp [rieszCoeff, mangoldt]
  rw [h₀, zero_mul, add_zero]
  congr 2
  apply sum_congr rfl
  intro n _
  simp only [shiftedCoeff, rieszCoeff, Nat.cast_add, Nat.cast_one]
  ring

/-- The finite arithmetic numerator has no character evaluations. Both factors
use the same cutoff, so the denominator is independent of the sample indices. -/
def rieszResidueGram (N : ℕ) (X : ℝ) (s z : ℂ) : ℂ :=
  (∑ n ∈ range (⌊X⌋₊+1), ∑ m ∈ range (⌊X⌋₊+1),
    rieszCoeff X s n * conj (rieszCoeff X z m) * residueSign N n m) /
      (rieszWeight (1/X) * conj (rieszWeight (1/X)))

theorem finiteLog_gram_eq_residues (N : ℕ) [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (X : ℝ) (s z : ℂ) :
    (2/(N.totient : ℂ)) * ∑ χ ∈ oddCharacters N, finiteLog χ s X * conj (finiteLog χ z X) =
      rieszResidueGram N X s z := by
  simp_rw [finiteLog_eq_sum, map_div₀, map_neg, div_mul_div_comm, neg_mul_neg,
    ← sum_div, ← mul_div_assoc]
  unfold rieszResidueGram
  rw [odd_character_gram_residues N he hN]

theorem approximateHardyKernel_eq_residues (N : ℕ) [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (X : ℝ) (s z : ℂ) :
    approximateHardyKernel N X s z =
      (rieszResidueGram N X s z - diagonalSeries N (s+conj z) - continuedModel N s (conj z)) /
        ((1+s)*(1+conj z)) := by
  rw [approximateHardyKernel, finiteLog_gram_eq_residues N he hN]

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.odd_character_gram_residues
#print axioms LiLiuRemoteRiesz.finiteLog_gram_eq_residues
#print axioms LiLiuRemoteRiesz.approximateHardyKernel_eq_residues

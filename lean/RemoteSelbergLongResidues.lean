import RemoteSelbergLongColumns
import RemoteRieszResidues

noncomputable section
open ConditionalGoldbach Finset LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Arithmetic coefficient for the synthesis of the Selberg samples at cutoff X. -/
def longResidueCoeff {r : ℕ} (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (n : ℕ) : ℂ :=
  (mangoldt n : ℂ)*smoothedPerronWeight X n*(∑ j, z j*(n : ℂ)^(-(1/2+s j)))

/-- Exact finite residue expression for the squared synthesis norm. -/
def longResidueEnergy {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let X := Real.exp (D*Real.log N)
  let A := range (⌊X⌋₊+1)
  let c := longResidueCoeff X s z
  (∑ n ∈ A, ∑ m ∈ A, c n * conj (c m) * residueSign N n m).re

theorem long_synthesis_eq_residues {N r : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (D : ℝ) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    ‖∑ j, z j • oddSample (longSample N D (s j))‖^2 = longResidueEnergy N D s z := by
  classical
  let X := Real.exp (D*Real.log N)
  let A := range (⌊X⌋₊+1)
  let c := longResidueCoeff X s z
  let g := fun χ : Character N => ∑ n ∈ A, c n * χ n
  have hpoly (χ : Character N) :
      (∑ j, z j * smoothedDirichletPolynomial χ X (1/2+s j)) = g χ := by
    simp only [smoothedDirichletPolynomial, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    dsimp only [c,longResidueCoeff]
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hsample : (∑ j, z j • oddSample (longSample N D (s j))) = -oddSample g := by
    ext χ
    change (∑ j, z j • oddSample (longSample N D (s j))).ofLp χ = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ j, z j*((Real.sqrt (2/(N.totient : ℝ)) : ℂ) *
      (-smoothedDirichletPolynomial χ.val X (1/2+s j)))) =
      -((Real.sqrt (2/(N.totient : ℝ)) : ℂ)*g χ.val)
    rw [← hpoly χ.val, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hsample, norm_neg, oddSample_norm_sq]
  change _ = (∑ n ∈ A, ∑ m ∈ A, c n * conj (c m) * residueSign N n m).re
  rw [← LiLiuRemoteRiesz.odd_character_gram_residues N he hN A c c]
  change _ = ((2/(N.totient : ℂ)) * ∑ χ ∈ oddCharacters N, g χ * conj (g χ)).re
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.long_synthesis_eq_residues

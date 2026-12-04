import RemotePrunedPrimeForm

noncomputable section
open ConditionalGoldbach Complex Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def prunedPrimeDiagonal {r : ℕ} (N : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, if largePrimeAt N n ∧ n.Coprime N ∧ ¬P n then
    ‖longResidueCoeff X s z n‖^2 else 0

/-- After an arbitrary deletion the odd-character Gram form is still positive semidefinite. -/
theorem neg_prunedPrimeDiagonal_le {N r : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (D : ℝ) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r))
    (P : ℕ → Prop) [DecidablePred P] :
    -prunedPrimeDiagonal N (Real.exp (D*Real.log N)) s z P ≤ prunedPrimeForm N D s z P := by
  classical
  let X := Real.exp (D*Real.log N)
  let S := range (⌊X⌋₊+1)
  let c (n : ℕ) := if largePrimeAt N n ∧ ¬P n then longResidueCoeff X s z n else 0
  let g (χ : Character N) := ∑ n ∈ S, c n * χ n
  let row (n m : ℕ) := (c n * conj (c m) * residueSign N n m).re
  have hnon : 0 ≤ ∑ n ∈ S, ∑ m ∈ S, row n m := by
    simp only [row, ← Complex.re_sum]
    rw [← LiLiuRemoteRiesz.odd_character_gram_residues N he hN S c c]
    change 0 ≤ ((2/(N.totient:ℂ)) * ∑ χ ∈ oddCharacters N, g χ * conj (g χ)).re
    simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  have htotal :
      (∑ n ∈ S, ∑ m ∈ S, if n = m ∨ 0 * N < n ∨ 0 * N < m then row n m else 0) =
        ∑ n ∈ S, ∑ m ∈ S, row n m := by
    apply sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    rw [ite_eq_left (by omega)]
  have hdiag :
      (∑ n ∈ S, if n.Coprime N then ‖c n‖^2 else 0) = prunedPrimeDiagonal N X s z P := by
    let d (n : ℕ) := if largePrimeAt N n ∧ n.Coprime N ∧ ¬P n then ‖longResidueCoeff X s z n‖^2 else 0
    calc
      _ = ∑ n ∈ S, d n := by
        apply sum_congr rfl fun n _ => ?_
        by_cases hn : largePrimeAt N n <;> by_cases hp : P n <;> by_cases hu : n.Coprime N <;>
          simp [d,c,hn,hp,hu]
      _ = _ := by
        change _ = ∑ n ∈ Icc 1 ⌊X⌋₊, d n
        symm
        apply sum_subset (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2))
        intro n hn hnot
        have h : n = 0 := by
          have hb := mem_range.mp hn
          have ho : ¬(1 ≤ n ∧ n ≤ ⌊X⌋₊) := fun h => hnot (mem_Icc.mpr h)
          omega
        simp [h,d,largePrimeAt,Nat.not_prime_zero]
  have hoff :
      (∑ n ∈ S, ∑ m ∈ S, if n ≠ m ∧ (0 * N < n ∨ 0 * N < m) then row n m else 0) =
        prunedPrimeForm N D s z P := by
    unfold prunedPrimeForm
    apply sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    by_cases hn : largePrimeAt N n <;> by_cases hm : largePrimeAt N m <;>
      by_cases hp : P n <;> by_cases hq : P m <;> simp [c,row,hn,hm,hp,hq,X]
  have heq := residue_split_diagonal hN 0 S c
  change (∑ n ∈ S, ∑ m ∈ S, if n = m ∨ 0 * N < n ∨ 0 * N < m then row n m else 0) =
    (∑ n ∈ S, if n.Coprime N then ‖c n‖^2 else 0) +
    ∑ n ∈ S, ∑ m ∈ S, if n ≠ m ∧ (0 * N < n ∨ 0 * N < m) then row n m else 0 at heq
  rw [htotal,hdiag,hoff] at heq
  change -prunedPrimeDiagonal N X s z P ≤ _
  linarith only [heq,hnon]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.neg_prunedPrimeDiagonal_le

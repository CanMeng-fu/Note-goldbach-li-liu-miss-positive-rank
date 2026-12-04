import RemotePrunedPrimeForm

noncomputable section
open Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Retained ordered edges with at least one endpoint at or below the cutoff A. -/
def prunedShortIncident {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (P : ℕ → Prop) [DecidablePred P] (A : ℝ) : ℝ :=
  let X := Real.exp (D*Real.log N)
  let S := range (⌊X⌋₊+1)
  let f := longResidueCoeff X s z
  ∑ n ∈ S, ∑ m ∈ S, if (largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m ∧ (0 < n ∨ 0 < m)) ∧
      ¬P n ∧ ¬P m ∧ ((n:ℝ)≤A ∨ (m:ℝ)≤A) then (f n * conj (f m) * residueSign N n m).re else 0

theorem prunedPrimeForm_split_short {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (P : ℕ → Prop) [DecidablePred P] (A : ℝ) :
    prunedPrimeForm N D s z P = prunedShortIncident N D s z P A +
      prunedPrimeForm N D s z (fun n => P n ∨ (n:ℝ)≤A) := by
  unfold prunedPrimeForm prunedShortIncident
  simp only [←sum_add_distrib]
  apply sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  by_cases hn : (n:ℝ)≤A <;> by_cases hm : (m:ℝ)≤A <;> simp [hn,hm]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prunedPrimeForm_split_short

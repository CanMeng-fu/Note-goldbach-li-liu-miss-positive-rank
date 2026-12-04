import RemoteMaskedBandPairs
import RemoteLargePrimeEnergy

noncomputable section
open Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def largePrimePairWeight (N n m : ℕ) : ℂ :=
  if largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m then residueSign N n m else 0

theorem largePrimePairWeight_norm_le (N n m : ℕ) : ‖largePrimePairWeight N n m‖ ≤ 1 := by
  unfold largePrimePairWeight residueSign
  split_ifs <;> norm_num

private theorem drop_zero_from_prefix {A : Type*} [AddCommMonoid A] (M : ℕ)
    (g : ℕ → A) (hg : g 0 = 0) :
    ∑ n ∈ range (M+1), g n = ∑ n ∈ Icc 1 M, g n := by
  symm
  apply sum_subset (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2))
  intro n hn hnot
  have hn0 : n = 0 := by
    simp only [mem_range, mem_Icc] at hn hnot
    omega
  simpa only [hn0] using hg

/-- If every contributing pair meets the band, the entire prefix is its masked complex sum. -/
theorem largePrime_prefix_eq_band_sum (N M : ℕ) (f : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P]
    (hcover : ∀ n ∈ Icc 1 M, ∀ m ∈ Icc 1 M, n ≠ m → residueSign N n m ≠ 0 → P n ∨ P m) :
    (∑ n ∈ range (M+1), ∑ m ∈ range (M+1),
      if largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m ∧ (0 < n ∨ 0 < m) then
        f n * conj (f m) * residueSign N n m else 0) =
      ∑ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M,
        if P n ∨ P m then largePrimePairWeight N n m * f n * conj (f m) else 0 := by
  let g (n m : ℕ) : ℂ :=
    if largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m ∧ (0 < n ∨ 0 < m) then
      f n * conj (f m) * residueSign N n m else 0
  have hz (n : ℕ) : g 0 n = 0 ∧ g n 0 = 0 := by simp [g, largePrimeAt, Nat.not_prime_zero]
  change (∑ n ∈ range (M+1), ∑ m ∈ range (M+1), g n m) = _
  rw [drop_zero_from_prefix M _ (by simp [(hz _).1])]
  apply sum_congr rfl fun n hn => ?_
  rw [drop_zero_from_prefix M _ (hz n).2]
  apply sum_congr rfl fun m hm => ?_
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  by_cases hedge : largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m
  · obtain ⟨hnp, hmp, hne⟩ := hedge
    by_cases hs : residueSign N n m = 0
    · simp [g, largePrimePairWeight, hnp, hmp, hne, hn0, hs]
    · have hhit := hcover n hn m hm hne hs
      simp [g, largePrimePairWeight, hnp, hmp, hne, hn0, hhit]
      ring
  · by_cases hhit : P n ∨ P m <;>
      simp [g, largePrimePairWeight, hn0, hedge, hhit]

theorem largePrimeFarOffDiagonal_eq_band_sum {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (P : ℕ → Prop) [DecidablePred P] :
    let X := Real.exp (D*Real.log N)
    let M := ⌊X⌋₊
    let f := longResidueCoeff X s z
    (∀ n ∈ Icc 1 M, ∀ m ∈ Icc 1 M, n ≠ m → residueSign N n m ≠ 0 → P n ∨ P m) →
      largePrimeFarOffDiagonal N 0 D s z = (∑ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M,
        if P n ∨ P m then largePrimePairWeight N n m * f n * conj (f m) else 0).re := by
  intro X M f hcover
  rw [← largePrime_prefix_eq_band_sum N M f P hcover]
  simp only [largePrimeFarOffDiagonal, zero_mul, Complex.re_sum, apply_ite Complex.re, Complex.zero_re,
    f, M, X]

/-- The large-prime off-diagonal form after discarding every pair with an endpoint in `P`. -/
def prunedPrimeForm {r : ℕ} (N : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  let X := Real.exp (D*Real.log N)
  let S := range (⌊X⌋₊+1)
  let f := longResidueCoeff X s z
  ∑ n ∈ S, ∑ m ∈ S, if (largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m ∧ (0 < n ∨ 0 < m)) ∧
      ¬P n ∧ ¬P m then (f n * conj (f m) * residueSign N n m).re else 0

theorem prunedPrimeForm_error {N r : ℕ} {D B L : ℝ} (hX : 1 < Real.exp (D*Real.log N))
    (s : Fin r → ℂ) (hs : ∀ j, 0 ≤ (s j).re) (z : EuclideanSpace ℂ (Fin r))
    (P : ℕ → Prop) [DecidablePred P]
    (hlocal : ∀ n ∈ Icc 1 ⌊Real.exp (D*Real.log N)⌋₊, P n →
      ‖longResidueCoeff (Real.exp (D*Real.log N)) s z n‖ ≤
        2*(r : ℝ)*Real.exp (-B*L)*lowAmplitude n*‖z‖) :
    |largePrimeFarOffDiagonal N 0 D s z - prunedPrimeForm N D s z P| ≤
      8*(Real.log 4+4)^2*(r : ℝ)^2*Real.exp (-B*L)*⌊Real.exp (D*Real.log N)⌋₊*‖z‖^2 := by
  let X := Real.exp (D*Real.log N)
  let M := ⌊X⌋₊
  let f := longResidueCoeff X s z
  let w (n m : ℕ) : ℂ :=
    if largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m ∧ (0 < n ∨ 0 < m) then residueSign N n m else 0
  let e (n m : ℕ) : ℂ := if P n ∨ P m then w n m * f n * conj (f m) else 0
  have hw (n m : ℕ) : ‖w n m‖ ≤ 1 := by
    dsimp only [w]
    unfold residueSign
    split_ifs <;> norm_num
  have hzero (n : ℕ) : e 0 n = 0 ∧ e n 0 = 0 := by
    simp [e, w, largePrimeAt, Nat.not_prime_zero]
  have hdiff : largePrimeFarOffDiagonal N 0 D s z - prunedPrimeForm N D s z P =
      (∑ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M, e n m).re := by
    calc
      _ = ∑ n ∈ range (M+1), ∑ m ∈ range (M+1), (e n m).re := by
        unfold largePrimeFarOffDiagonal prunedPrimeForm
        simp only [zero_mul, ← sum_sub_distrib]
        apply sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
        by_cases h : largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m ∧ (0 < n ∨ 0 < m)
        · by_cases hn : P n <;> by_cases hm : P m <;>
            simp [e, w, h, hn, hm, f, X] <;> ring
        · simp [e, w, h]
      _ = _ := by
        rw [drop_zero_from_prefix M _ (by simp [(hzero _).1])]
        simp only [Complex.re_sum]
        exact sum_congr rfl fun n _ => drop_zero_from_prefix M _ (by simp [(hzero n).2])
  rw [hdiff]
  exact (Complex.abs_re_le_norm _).trans (masked_band_pair_mass hX ((Nat.one_le_floor_iff _).2 hX.le)
    s hs z P w (fun n _ m _ => hw n m) hlocal)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prunedPrimeForm_error
#print axioms LiLiuRemoteSelberg.largePrimePairWeight_norm_le
#print axioms LiLiuRemoteSelberg.largePrime_prefix_eq_band_sum
#print axioms LiLiuRemoteSelberg.largePrimeFarOffDiagonal_eq_band_sum

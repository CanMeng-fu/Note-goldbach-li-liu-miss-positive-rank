import RemoteLongPrimeFloor
import RemoteWeightedPairSplit

noncomputable section
open Filter Finset
open scoped Topology

namespace LiLiuRemoteSelberg

/-- The positive diagonal from primes above the lower polynomial cutoff
is small on the whole grid, uniformly in its common height translation. -/
theorem eventually_product_diagonal_le {a η : ℝ} (ha : 1 < a) (hη : 0 < η) :
    ∀ᶠ c : ℝ in atTop, 1 < c ∧ ∀ D : ℝ, 0 < D →
      ∀ᶠ N : ℕ in atTop, let L := Real.log N
        ∀ r : ℕ, (r : ℝ) ≤ 2*L^2 → ∀ (v : ℝ) (z : EuclideanSpace ℂ (Fin r)),
          prunedPrimeDiagonal N (Real.exp (D*L)) (fun j => shiftPoint c L v j) z
            (fun n => (n : ℝ) ≤ Real.exp (a*L)) ≤ η*modelGain c*L^2*‖z‖^2 := by
  filter_upwards [eventually_bandCost_small ha (half_pos hη)] with c hc
  obtain ⟨hc,hac,hcost⟩ := hc
  have hcp := zero_lt_one.trans hc
  have hg := modelGain_pos hcp
  refine ⟨hc,?_⟩
  intro D hD
  filter_upwards [eventually_polynomial_band_upper (zero_lt_one.trans ha) hcp hac
    (mul_pos (half_pos hη) hg) D, eventually_ge_atTop (2 : ℕ)] with N hband hn
  intro L r hr v z
  let X := Real.exp (D*L)
  let A := Real.exp (a*L)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos hD hL)
  have hcmp := pruned_rows_le_prime_band (N := N) hX A X c L v (fun n => (n : ℝ) ≤ A)
    (by
      intro p hp _ _ hkeep
      exact ⟨lt_of_not_ge hkeep, (Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Icc.mp hp).2⟩) z
  change prunedPrimeDiagonal N X (fun j => shiftPoint c L v j) z
    (fun n => (n : ℝ) ≤ A) ≤ gridBandEnergy N a D c z at hcmp
  have hb : 2*bandCost a c + η/2*modelGain c ≤ η*modelGain c := by linarith only [hcost]
  exact (hcmp.trans (hband r hr z)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg L)) (sq_nonneg ‖z‖))

/-- Any diagonal weight bounded by one and supported above the cutoff
is dominated by the corresponding unweighted positive diagonal. -/
theorem weighted_prime_diag_le_pruned {r : ℕ} (N : ℕ) (D A : ℝ)
    (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ)
    (hw : ∀ p, w p p ≤ 1) (hzero : ∀ p : ℕ, (p : ℝ) ≤ A → w p p = 0) :
    weightedPrimeDiag N D s z w ≤
      prunedPrimeDiagonal N (Real.exp (D*Real.log N)) s z (fun n => (n : ℝ) ≤ A) := by
  classical
  let X := Real.exp (D*Real.log N)
  have hI : range (⌊X⌋₊+1) = insert 0 (Icc 1 ⌊X⌋₊) := by
    ext n
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  have hz : 0 ∉ Icc 1 ⌊X⌋₊ := by simp
  have hzeroPrime : ¬largePrimeAt N 0 := fun h => Nat.not_prime_zero h.1
  unfold weightedPrimeDiag prunedPrimeDiagonal
  dsimp only
  rw [sum_filter, hI, sum_insert hz, ite_eq_right hzeroPrime, zero_add]
  apply sum_le_sum
  intro p _
  change (if largePrimeAt N p then
    (if p.Coprime N then ‖longResidueCoeff X s z p‖^2 * w p p else 0) else 0) ≤
      if largePrimeAt N p ∧ p.Coprime N ∧ ¬(p : ℝ) ≤ A then ‖longResidueCoeff X s z p‖^2 else 0
  by_cases hp : largePrimeAt N p
  · by_cases hcop : p.Coprime N
    · by_cases hcut : (p : ℝ) ≤ A
      · rw [ite_eq_left hp, ite_eq_left hcop, ite_eq_right (fun h => h.2.2 hcut),
          hzero p hcut, mul_zero]
      · rw [ite_eq_left hp, ite_eq_left hcop, ite_eq_left ⟨hp,hcop,hcut⟩]
        exact mul_le_of_le_one_right (sq_nonneg _) (hw p)
    · rw [ite_eq_left hp, ite_eq_right hcop, ite_eq_right (fun h => hcop h.2.1)]
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.1)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_product_diagonal_le
#print axioms LiLiuRemoteSelberg.weighted_prime_diag_le_pruned

import RemoteSelbergBandSynthesis
import RemoteShiftedModelGain
import RemoteLargePrimeEnergy

noncomputable section
open Finset Complex ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem retained_prime_row_le {r p : ℕ} (hp : p.Prime) {X : ℝ} (hX : 1<X)
    (c L v : ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    ‖longResidueCoeff X (fun j => shiftPoint c L v j) z p‖^2 ≤
      (Real.log p)^2 * ‖∑ j, z j*(p:ℂ)^(-(1/2+gridPoint c L j))‖^2 := by
  let phase := (p:ℂ)^(-((v:ℂ)*I))
  have hunit : ‖phase‖=1 := by
    dsimp only [phase]
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp
  have hpow (j : Fin r) : (p:ℂ)^(-(1/2+shiftPoint c L v j)) =
      (p:ℂ)^(-(1/2+gridPoint c L j))*phase := by
    rw [shiftPoint_eq]
    dsimp only [phase]
    rw [←Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    congr 1
    ring
  have hsum : (∑ j, z j * (p:ℂ)^(-(1/2+shiftPoint c L v j))) =
      (∑ j, z j*(p:ℂ)^(-(1/2+gridPoint c L j)))*phase := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [hpow,mul_assoc]
  have hw := smoothedPerronWeight_nonneg_le_one hX p
  have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_natCast_nonneg _
  rw [longResidueCoeff,hsum,show mangoldt p=Real.log p from ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw.1,abs_of_nonneg hlog,
    hunit,mul_one,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_of_le_one_right (sq_nonneg _)
  simpa using pow_le_pow_left₀ hw.1 hw.2 2

/-- A common imaginary translation leaves each unweighted prime row unchanged
in norm. Restricting to a covered subset and inserting Selberg weights costs no mass. -/
theorem pruned_rows_le_prime_band {N r : ℕ} {X : ℝ} (hX : 1<X) (A B c L v : ℝ)
    (P : ℕ → Prop) [DecidablePred P]
    (hcover : ∀ p ∈ Icc 1 ⌊X⌋₊, largePrimeAt N p → p.Coprime N → ¬P p → A<(p:ℝ) ∧ (p:ℝ)≤B)
    (z : EuclideanSpace ℂ (Fin r)) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, if largePrimeAt N n ∧ n.Coprime N ∧ ¬P n then
      ‖longResidueCoeff X (fun j => shiftPoint c L v j) z n‖^2 else 0) ≤
    (∑ i, ∑ j, (z i*conj (z j))*primeBand N A B (gridPoint c L i+conj (gridPoint c L j))).re := by
  let S := (Icc 1 ⌊X⌋₊).filter (fun n => largePrimeAt N n ∧ n.Coprime N ∧ ¬P n)
  have hsub : S ⊆ bandPrimes N A B := by
    intro p hp
    obtain ⟨hI,hl,hcop,hP⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := hcover p hI hl hcop hP
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt' hl.1.ne_zero).mpr hlo, Nat.le_floor hhi⟩,
      hl.1,hcop⟩
  rw [←primeBand_synthesis N A B (fun i : Fin r => gridPoint c L i) (fun i => z i), ←sum_filter]
  apply (sum_le_sum (s:=S) (fun p hp => retained_prime_row_le (mem_filter.mp hp).2.1.1 hX c L v z)).trans
  exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.pruned_rows_le_prime_band

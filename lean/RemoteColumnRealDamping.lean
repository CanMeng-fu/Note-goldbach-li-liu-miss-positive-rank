import RemotePrimeRatioExpansion

noncomputable section
open ConditionalGoldbach Complex Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

theorem longResidueCoeff_real_damping {r : ℕ} (X c u : ℝ) {L : ℝ} (_hL : 0 < L)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) {p : ℕ} (hp : 0 < p) :
    longResidueCoeff X (fun j => line (c/L) (t j)) z p =
      (Real.exp (-(c-u)*(Real.log p/L)) : ℂ) *
        longResidueCoeff X (fun j => line (u/L) (t j)) z p := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let d : ℂ := (Real.exp (-(c-u)*(Real.log p/L)) : ℂ)
  have hpow (j : Fin r) : (p:ℂ)^(-(1/2+line (c/L) (t j))) =
      d*(p:ℂ)^(-(1/2+line (u/L) (t j))) := by
    simp only [d,Complex.cpow_def_of_ne_zero hp0,Complex.ofReal_exp,← Complex.exp_add,
      ← Complex.natCast_log,line,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_sub]
    congr 1
    ring
  change _ = d * _
  simp only [longResidueCoeff,hpow,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem signed_pair_real_damping {r : ℕ} (N : ℕ) (X c u : ℝ) {L : ℝ} (hL : 0 < L)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let a := fun v n => longResidueCoeff X (fun j => line (v/L) (t j)) z n
    a c p * conj (a c q) * residueSign N p q =
      (Real.exp (-(c-u)*((Real.log p+Real.log q)/L)) : ℂ) *
        (a u p * conj (a u q) * residueSign N p q) := by
  dsimp only
  rw [longResidueCoeff_real_damping X c u hL t z hp, longResidueCoeff_real_damping X c u hL t z hq,
    map_mul,Complex.conj_ofReal]
  rw [show -(c-u)*((Real.log p+Real.log q)/L) =
    -(c-u)*(Real.log p/L) + -(c-u)*(Real.log q/L) by ring,Real.exp_add,Complex.ofReal_mul]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.longResidueCoeff_real_damping
#print axioms LiLiuRemoteSelberg.signed_pair_real_damping

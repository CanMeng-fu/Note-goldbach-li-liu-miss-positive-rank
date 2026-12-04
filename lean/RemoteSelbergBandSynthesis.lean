import RemoteSelbergBandPNT
import RemotePeriodGram
import ConditionalGoldbach.Proofs.CharacterSeries

noncomputable section
open Complex Finset MeasureTheory
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem norm_sq_expansion {r : ℕ} (z f : Fin r → ℂ) :
    ((‖∑ i, z i*f i‖^2:ℝ):ℂ) = ∑ i, ∑ j, (z i*conj (z j))*(f i*conj (f j)) := by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum]
  simp only [map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The exact Gram identity for the unramified primes in a band. -/
theorem primeBand_synthesis {r : ℕ} (N : ℕ) (A B : ℝ) (s z : Fin r → ℂ) :
    (∑ p ∈ bandPrimes N A B, (Real.log p)^2 *
      ‖∑ i, z i*(p:ℂ)^(-(1/2+s i))‖^2) =
      (∑ i, ∑ j, (z i*conj (z j))*primeBand N A B (s i+conj (s j))).re := by
  classical
  let S := bandPrimes N A B
  let L (p : ℕ) := (Real.log p:ℂ)
  let f (p : ℕ) (i : Fin r) := (p:ℂ)^(-(1/2+s i))
  have hpair (p : ℕ) (hp : p ∈ S) (i j : Fin r) :
      L p^2 * (f p i * conj (f p j)) = bandWeight (s i+conj (s j)) p * L p := by
    have h0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.1.ne_zero
    dsimp only [f]
    rw [ConditionalGoldbach.conj_natCast_cpow,← Complex.cpow_add _ _ h0]
    simp only [map_neg,map_add,map_div₀,map_one,map_ofNat]
    rw [show -(1/2+s i) + -(1/2+conj (s j)) = -1-(s i+conj (s j)) by ring]
    simp only [L,bandWeight,Complex.ofReal_natCast]
    ring
  have hcomplex : ((∑ p ∈ S, (Real.log p)^2 * ‖∑ i, z i * f p i‖^2 : ℝ):ℂ) =
      ∑ i, ∑ j, (z i*conj (z j))*primeBand N A B (s i+conj (s j)) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul, norm_sq_expansion]
    simp only [Complex.ofReal_pow,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [primeBand,mul_sum]
    apply sum_congr rfl
    intro p hp
    change L p^2 * ((z i*conj (z j)) * (f p i*conj (f p j))) = _
    rw [mul_left_comm, hpair p hp]
  exact congrArg Complex.re hcomplex

/-- Integrating the Hermitian exponential Gram sum gives the weighted norm
square of the trigonometric polynomial on one complete period. -/
theorem bandIntegral_synthesis {r : ℕ} {c : ℝ} (_hc : 0 < c) (z : Fin r → ℂ) :
    (∑ i, ∑ j, (z i*conj (z j)) *
      ∫ u in (1/c)..(2/c), (u:ℂ)*Complex.exp
        (-(2*(c:ℂ)+I*(2*(Real.pi:ℂ)*c*((i.val:ℂ)-(j.val:ℂ))))*(u:ℂ))).re =
      ∫ u in (1/c)..(2/c), (u*Real.exp (-2*c*u)) *
        ‖∑ i, z i*Complex.exp (-2*(Real.pi:ℂ)*I*(i.val:ℂ)*u/((1/c:ℝ):ℂ))‖^2 := by
  let phase (i : Fin r) (u : ℝ) := -2*(Real.pi:ℂ)*I*(i.val:ℂ)*u/((1/c:ℝ):ℂ)
  let T (i j : Fin r) (u : ℝ) := (u:ℂ)*Complex.exp
    (-(2*(c:ℂ)+I*(2*(Real.pi:ℂ)*c*((i.val:ℂ)-(j.val:ℂ))))*(u:ℂ))
  let W (u : ℝ) := u*Real.exp (-2*c*u)
  have hW (i j : Fin r) (u : ℝ) :
      (W u:ℂ) * (Complex.exp (phase i u)*conj (Complex.exp (phase j u))) = T i j u := by
    dsimp only [W,T]
    rw [Complex.ofReal_mul,Complex.ofReal_exp,← Complex.exp_conj, mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    dsimp only [phase]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv,
      Complex.ofReal_ofNat, map_mul, map_neg,map_ofNat,Complex.conj_ofReal,
      Complex.conj_I,Complex.conj_natCast,div_eq_mul_inv,one_mul,inv_inv]
    ring
  let Q (i j : Fin r) (u : ℝ) := (z i*conj (z j))*T i j u
  have cont (i j : Fin r) : Continuous (Q i j) := by unfold Q T; fun_prop
  have pt (u : ℝ) : (↑(W u*‖∑ i, z i*Complex.exp (phase i u)‖^2 : ℝ):ℂ) =
      ∑ i, ∑ j, Q i j u := by
    rw [Complex.ofReal_mul, norm_sq_expansion]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm, hW]
  have eq : (↑(∫ u in (1/c)..(2/c), W u*‖∑ i, z i*Complex.exp (phase i u)‖^2 : ℝ):ℂ) =
      ∑ i, ∑ j, (z i*conj (z j)) * ∫ u in (1/c)..(2/c), T i j u := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [pt]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum univ (fun j _ => cont i j)).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum (fun j _ => (cont i j).intervalIntegrable _ _)]
    simp only [Q, intervalIntegral.integral_const_mul]
  exact (congrArg Complex.re eq).symm

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.primeBand_synthesis
#print axioms LiLiuRemoteSelberg.bandIntegral_synthesis

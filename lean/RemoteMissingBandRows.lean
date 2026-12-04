import RemoteSelbergBandSynthesis
import RemoteSelbergGridEntries
import RemoteDiagonalCancellation
import RemoteDiagonalTailMass

noncomputable section
open ConditionalGoldbach Complex Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem band_prime_phase {r p : ℕ} (hp : 0 < p) (σ : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) :
    (Real.log p)^2 * ‖∑ j, z j * (p:ℂ)^(-(1/2+line σ (t j)))‖^2 =
      (Real.log p)^2 / (p:ℝ) * (p:ℝ)^(-2*σ) * ‖∑ j, z j * (p:ℂ)^(-I*(t j))‖^2 := by
  have hr : 0 < (p:ℝ) := by exact_mod_cast hp
  have hn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let w := (p:ℝ)^(-(1/2+σ) : ℝ)
  have hf (j : Fin r) : (p:ℂ)^(-(1/2+line σ (t j))) = (w:ℂ) * (p:ℂ)^(-I*(t j)) := by
    dsimp only [w]
    rw [Complex.ofReal_cpow hr.le, Complex.ofReal_natCast, ← Complex.cpow_add _ _ hn]
    congr 1
    push_cast
    simp [line]
    ring
  have hpoly : (∑ j, z j * (p:ℂ)^(-(1/2+line σ (t j)))) =
      (w:ℂ) * (∑ j, z j * (p:ℂ)^(-I*(t j))) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [hf]; ring
  have hw : w^2 = (p:ℝ)⁻¹ * (p:ℝ)^(-2*σ) := by
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    rw [show -(1/2+σ) * (2:ℕ) = -1 + -2*σ by push_cast; ring,
      Real.rpow_add hr, Real.rpow_neg_one]
  rw [hpoly, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hw]
  ring

/-- The entire unramified band beyond the Perron cutoff occurs in the missing diagonal. -/
theorem remote_prime_band_le_diagonal_loss {N r : ℕ} (hN : 2 ≤ N) {a c D : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hDa : D ≤ a) (z : EuclideanSpace ℂ (Fin r)) :
    let L := Real.log (N:ℝ)
    let s (j : Fin r) := gridPoint c L j
    (∑ i, ∑ j, z i * conj (z j) * primeBand N (Real.exp (a*L)) (Real.exp (2*a*L))
      (s i + conj (s j))).re ≤
      analyticDiagonal N s z - finiteDiagonal N (Real.exp (D*L)) s z := by
  intro L s
  let σ := c/L
  let t (j : Fin r) := gridHeight c L j
  let X := Real.exp (D*L)
  let P := bandPrimes N (Real.exp (a*L)) (Real.exp (2*a*L))
  let f (m : ℕ) := diagonalTailTerm N X σ m * ‖∑ j, z j * ((m+1:ℕ):ℂ)^(-I*(t j))‖^2
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos hD hL)
  have hσ : 0 < σ := div_pos hc hL
  have fn (m : ℕ) : 0 ≤ f m := mul_nonneg (diagonalTailTerm_nonneg N hX σ m) (sq_nonneg _)
  have hs : Summable f := by
    apply ((diagonalTailTerm_summable N hX hσ).mul_left ((∑ j, ‖z j‖)^2)).of_nonneg_of_le fn
    intro m
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (diagonalTailTerm_nonneg N hX σ m)
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m)]
    simp
  have feq (p : ℕ) (hp : p ∈ P) :
      (Real.log p)^2 * ‖∑ j, z j * (p:ℂ)^(-(1/2+s j))‖^2 = f (p-1) := by
    obtain ⟨hI, hprime, hcop⟩ := mem_filter.mp hp
    have hid : p-1+1=p := by have := hprime.pos; omega
    have hh : Real.exp (a*L) < (p:ℝ) :=
      (Nat.floor_lt (Real.exp_pos _).le).mp (mem_Ioc.mp hI).1
    have he : X ≤ (p:ℝ) := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hDa hL.le)).trans hh.le
    change (Real.log p)^2 * ‖∑ j, z j * (p:ℂ)^(-(1/2+line σ (t j)))‖^2 = _
    rw [band_prime_phase hprime.pos]
    simp only [f, diagonalTailTerm, diagonalCoefficient, hid, ite_eq_left hcop, mangoldt,
      ArithmeticFunction.vonMangoldt_apply_prime hprime, smoothedPerronWeight_eq_zero_of_le hX p he,
      zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one]
  rw [← primeBand_synthesis N (Real.exp (a*L)) (Real.exp (2*a*L)) s (fun i => z i)]
  change (∑ p ∈ P, _) ≤ analyticDiagonal N (fun j => line σ (t j)) z -
    finiteDiagonal N X (fun j => line σ (t j)) z
  rw [analytic_sub_finite_eq_tsum N hσ hX t z]
  change _ ≤ ∑' m, f m
  calc
    _ = ∑ p ∈ P, f (p-1) := sum_congr rfl feq
    _ = ∑ m ∈ P.image (fun p => p-1), f m := by
      apply (sum_image ?_).symm
      intro p hp q hq he
      have hp' : p.Prime := (mem_filter.mp hp).2.1
      have hq' : q.Prime := (mem_filter.mp hq).2.1
      have := hp'.pos
      have := hq'.pos
      dsimp at he
      omega
    _ ≤ _ := hs.sum_le_tsum _ (fun n _ => fn n)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.remote_prime_band_le_diagonal_loss

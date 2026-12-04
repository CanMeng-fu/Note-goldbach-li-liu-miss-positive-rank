import Mathlib

namespace LiLiuKernelSeries

/-- The coprime part of the von Mangoldt diagonal converges absolutely
throughout the half-plane used by the residual kernel. -/
theorem summable_norm_diagonal (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n : ℕ => ‖if 0 < n ∧ Nat.Coprime n N then
      (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0‖) := by
  let ε := w.re / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (2 * ε - (1 + w.re))) :=
    Real.summable_nat_rpow.mpr (by dsimp [ε]; linarith)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ (hs.mul_left (ε ^ 2)⁻¹)
  intro n
  by_cases hn : 0 < n ∧ Nat.Coprime n N
  · rw [ite_eq_left hn, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hn.1, Complex.add_re, Complex.one_re]
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn.1
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) ^ ε / ε :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_natCast_le_rpow_div n hε)
    calc
      ArithmeticFunction.vonMangoldt n ^ 2 / (n : ℝ) ^ (1 + w.re)
          ≤ ((n : ℝ) ^ ε / ε) ^ 2 / (n : ℝ) ^ (1 + w.re) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hΛ 2)
          (Real.rpow_nonneg hx.le _)
      _ = (ε ^ 2)⁻¹ * (n : ℝ) ^ (2 * ε - (1 + w.re)) := by
        have hpow : (n : ℝ) ^ (2 * ε) = ((n : ℝ) ^ ε) ^ 2 := by
          simpa [mul_comm] using Real.rpow_mul_natCast hx.le ε 2
        rw [Real.rpow_sub hx, hpow, div_pow]
        ring
  · simp only [ite_eq_right hn, norm_zero]
    positivity

/-- The odd unramified Euler factors have a convergent product when
the real part of the exponent is positive. -/
theorem multipliable_euler (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Multipliable (fun p : ℕ => if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then
      1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1) := by
  let u : ℕ → ℂ := fun p => if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then
    (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 0
  have hs : Summable (fun p : ℕ => (p : ℝ) ^ (-w.re - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hu : Summable (fun p => ‖u p‖) := by
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) ?_ (hs.mul_left 3)
    intro p
    dsimp only [u]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      have hp0 : 0 < (p : ℝ) := by linarith
      have hp2 : 0 < (p : ℝ) - 2 := by linarith
      have hr : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
        calc
          ‖(p : ℂ) - 2‖ = ‖(((p : ℝ) - 2 : ℝ) : ℂ)‖ := by push_cast; rfl
          _ = (p : ℝ) - 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp2]
      rw [norm_div, hr, Complex.norm_natCast_cpow_of_pos hp.1.pos,
        Complex.neg_re, Real.rpow_sub_one hp0.ne']
      rw [div_le_iff₀ hp2]
      calc
        (p : ℝ) ^ (-w.re) = ((p : ℝ) ^ (-w.re) / p) * p := by field_simp
        _ ≤ ((p : ℝ) ^ (-w.re) / p) * (3 * (p - 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    · simp only [norm_zero]
      positivity
  convert (multipliable_one_add_of_summable hu) using 1
  funext p
  dsimp only [u]
  split_ifs <;> simp

end LiLiuKernelSeries

#print axioms LiLiuKernelSeries.summable_norm_diagonal
#print axioms LiLiuKernelSeries.multipliable_euler

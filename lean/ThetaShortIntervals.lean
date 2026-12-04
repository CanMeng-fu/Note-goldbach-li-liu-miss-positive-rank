import Mathlib
import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

open Filter
open scoped Topology

namespace LiLiuThetaShortIntervals

private theorem intervals_of_theta_error
    (hPNT : ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log (N : ℝ)) ^ 2⌋₊
      ∀ a b : ℝ, (N : ℝ) / 4 ≤ a → b ≤ 3 * (N : ℝ) / 4 →
        (N : ℝ) / (200 * (k : ℝ)) ≤ b - a →
          (b - a) / 2 ≤ Chebyshev.theta b - Chebyshev.theta a := by
  obtain ⟨C, hC, c, hc, hbound⟩ := hPNT
  have hdec : Tendsto (fun y : ℝ => y ^ (4 : ℕ) * Real.exp (-c * y)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 : ℕ) c hc
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    (hdec.eventually_le_const (by positivity : (0 : ℝ) < 1 / (3200 * C)))
  have hlogN : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hlarge : ∀ᶠ N : ℕ in atTop, 4 * Real.exp (Y ^ 2) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (16 : ℕ), hlogN, hlarge] with N h16 hlogN hlarge
  let k := max 1 ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  change ∀ a b : ℝ, _ → _ → (N : ℝ) / (200 * (k : ℝ)) ≤ b - a → _
  have hNr : 16 ≤ (N : ℝ) := by exact_mod_cast h16
  have hk : 0 < (k : ℝ) := by
    have : 1 ≤ k := le_max_left _ _
    exact_mod_cast (show 0 < k by omega)
  have hklog : (k : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
    dsimp [k]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by nlinarith [sq_nonneg (Real.log (N : ℝ) - 1)])
      (Nat.floor_le (sq_nonneg _))
  have pointwise (x : ℝ) (hx : (N : ℝ) / 4 ≤ x) (hxN : x ≤ N) :
      |Chebyshev.theta x - x| ≤ (N : ℝ) / (800 * k) := by
    have hx4 : 4 ≤ x := by linarith
    have hxpos : 0 < x := by linarith
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    let y := Real.sqrt (Real.log x)
    have hy2 : y ^ 2 = Real.log x := Real.sq_sqrt hlogx
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hyY : Y ≤ y := by
      have hl : Y ^ 2 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 (by linarith)
      nlinarith
    have hNxx : (N : ℝ) ≤ x ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx4) hxpos.le]
    have hlog : Real.log (N : ℝ) ≤ 2 * Real.log x := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (by linarith : 0 < (N : ℝ)) hNxx
    have hkpoly : (k : ℝ) ≤ 4 * y ^ 4 := by
      calc
        _ ≤ (Real.log (N : ℝ)) ^ 2 := hklog
        _ ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ (by linarith) hlog _
        _ = _ := by rw [← hy2]; ring
    have hsmall : y ^ 4 * Real.exp (-c * y) ≤ 1 / (3200 * C) := hY y hyY
    have hfactor : 800 * (k : ℝ) * C * Real.exp (-c * y) ≤ 1 := by
      have hh := (le_div_iff₀ (by positivity : 0 < 3200 * C)).1 hsmall
      have hmul := mul_le_mul_of_nonneg_right hkpoly (mul_nonneg hC.le (Real.exp_pos (-c * y)).le)
      nlinarith only [hh, hmul]
    have hcoef : C * Real.exp (-c * y) ≤ 1 / (800 * (k : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [hfactor]
    calc
      _ ≤ C * x * Real.exp (-c * y) := hbound x (by linarith)
      _ = x * (C * Real.exp (-c * y)) := by ring
      _ ≤ (N : ℝ) * (1 / (800 * (k : ℝ))) :=
        mul_le_mul hxN hcoef (mul_nonneg hC.le (Real.exp_pos _).le) (by linarith)
      _ = _ := by ring
  intro a b ha hb hlength
  have hab : a ≤ b := by
    have : 0 ≤ (N : ℝ) / (200 * (k : ℝ)) := by positivity
    linarith
  have hEa := (abs_le.mp (pointwise a ha (by linarith))).2
  have hEb := (abs_le.mp (pointwise b (ha.trans hab) (by linarith))).1
  have hratio : (N : ℝ) / (200 * (k : ℝ)) = 4 * ((N : ℝ) / (800 * (k : ℝ))) := by ring
  linarith

/-- Each central interval of length at least `N / (200 * k)` contains prime
logarithmic mass at least half its length, uniformly for sufficiently large `N`. -/
theorem central_short_theta_mass :
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log (N : ℝ)) ^ 2⌋₊
      ∀ a b : ℝ, (N : ℝ) / 4 ≤ a → b ≤ 3 * (N : ℝ) / 4 →
        (N : ℝ) / (200 * (k : ℝ)) ≤ b - a →
          (b - a) / 2 ≤ Chebyshev.theta b - Chebyshev.theta a :=
  intervals_of_theta_error AnalyticNumberTheory.PrimeDistribution.abs_theta_sub_id_le_exp

#print axioms AnalyticNumberTheory.PrimeDistribution.abs_theta_sub_id_le_exp
#print axioms central_short_theta_mass

end LiLiuThetaShortIntervals

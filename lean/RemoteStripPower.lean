import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter
open scoped Topology

namespace LiLiuRemotePole

noncomputable def stripWidth (N : ℕ) (u : ℂ) : ℂ :=
  u / (Real.log N : ℂ)

private theorem log_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log N :=
  Real.log_pos (by exact_mod_cast (show 1 < N by omega))

theorem norm_stripWidth {N : ℕ} (_hN : 2 ≤ N) (u : ℂ) :
    ‖stripWidth N u‖ = ‖u‖ / Real.log N := by
  rw [stripWidth, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]

theorem stripWidth_re_pos {N : ℕ} (hN : 2 ≤ N) {u : ℂ} (hu : 0 < u.re) :
    0 < (stripWidth N u).re := by
  rw [stripWidth, Complex.div_ofReal_re]
  exact div_pos hu (log_pos hN)

theorem stripWidth_tendsto (u : ℂ) :
    Tendsto (fun N : ℕ => stripWidth N u) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (tendsto_const_nhds (x := ‖u‖)).div_atTop hL |>.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  exact (norm_stripWidth hN u).symm

/-- The moving base contributes exactly the fixed exponential across the logarithmic strip. -/
theorem pi_div_cpow_stripWidth {N : ℕ} (hN : 2 ≤ N) (u : ℂ) :
    ((Real.pi : ℂ) / N) ^ (stripWidth N u) =
      Complex.exp (-u) * (Real.pi : ℂ) ^ (stripWidth N u) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hnc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hlog : Complex.log ((Real.pi : ℂ) / N) =
      (Real.log Real.pi : ℂ) - (Real.log N : ℂ) := by
    rw [← Complex.ofReal_natCast N, ← Complex.ofReal_div,
      ← Complex.ofReal_log (div_nonneg Real.pi_pos.le hn.le), Real.log_div Real.pi_ne_zero hn.ne',
      Complex.ofReal_sub]
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hpc hnc), hlog,
    Complex.cpow_def_of_ne_zero hpc, ← Complex.ofReal_log Real.pi_pos.le, ← Complex.exp_add]
  congr 1
  have hL : (Real.log N : ℂ) ≠ 0 := by exact_mod_cast (log_pos hN).ne'
  unfold stripWidth
  field_simp
  ring

theorem pi_div_cpow_stripWidth_tendsto (u : ℂ) :
    Tendsto (fun N : ℕ => ((Real.pi : ℂ) / N) ^ (stripWidth N u)) atTop (𝓝 (Complex.exp (-u))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc := (continuousAt_const_cpow (b := 0) hpi).tendsto.comp (stripWidth_tendsto u)
  have h := hc.const_mul (Complex.exp (-u))
  simp only [Complex.cpow_zero, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  exact (pi_div_cpow_stripWidth hN u).symm

end LiLiuRemotePole

#print axioms LiLiuRemotePole.norm_stripWidth
#print axioms LiLiuRemotePole.stripWidth_re_pos
#print axioms LiLiuRemotePole.stripWidth_tendsto
#print axioms LiLiuRemotePole.pi_div_cpow_stripWidth
#print axioms LiLiuRemotePole.pi_div_cpow_stripWidth_tendsto

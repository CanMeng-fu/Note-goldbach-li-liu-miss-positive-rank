import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

/-- A power saving in the hyperbola cutoff absorbs the fifth power of the logarithm. -/
theorem eventually_hyperbola_scale {δ B η : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, B * (1 + Real.log N)^5 *
      Real.sqrt (Real.exp ((2 - δ) * Real.log N)) / (N : ℝ) ≤ η := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdecay : Tendsto (fun t : ℝ => t^5 * Real.exp (-(δ/2) * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 : ℕ) (δ/2) (by positivity)
  filter_upwards [hlog.eventually_ge_atTop 1,
    (hdecay.comp hlog).eventually_le_const (div_pos hη (show 0 < 32 * B by positivity)),
    eventually_ge_atTop (1 : ℕ)] with N hL hsmall hN
  let L := Real.log N
  change 1 ≤ L at hL
  change L^5 * Real.exp (-(δ/2) * L) ≤ η / (32 * B) at hsmall
  have hratio : Real.sqrt (Real.exp ((2 - δ) * L)) / (N : ℝ) =
      Real.exp (-(δ/2) * L) := by
    rw [← Real.exp_half]
    conv_lhs => rhs; rw [← Real.exp_log (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
    rw [← Real.exp_sub]
    congr 1
    dsimp only [L]
    ring
  change B * (1 + L)^5 * Real.sqrt (Real.exp ((2 - δ) * L)) / (N : ℝ) ≤ η
  rw [mul_div_assoc, hratio]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + L by linarith) (show 1 + L ≤ 2 * L by linarith) 5
  calc
    _ ≤ B * (2 * L)^5 * Real.exp (-(δ/2) * L) := by gcongr
    _ = (L^5 * Real.exp (-(δ/2) * L)) * (32 * B) := by ring
    _ ≤ η := (le_div_iff₀ (by positivity)).mp hsmall

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_hyperbola_scale

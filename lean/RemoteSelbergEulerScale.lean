import RemoteConductorScale

noncomputable section
open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

/-- The conductor contribution from its distinct prime divisors. -/
def eulerSize (N : ℕ) : ℝ :=
  ∑ p ∈ N.primeFactors, Real.log p / Real.sqrt p

theorem eulerSize_sublog (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, eulerSize N ≤ ε * Real.log N := by
  have h := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop
  have hw : Tendsto (fun p : ℕ => (Real.sqrt p)⁻¹) atTop (𝓝 0) := h
  filter_upwards [(LiLiuRemoteConductor.primeFactors_log_weight_isLittleO _ hw).bound hε] with N hN
  have hn : 0 ≤ eulerSize N := Finset.sum_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.sqrt_nonneg _)
  simp only [← div_eq_mul_inv] at hN
  change ‖eulerSize N‖ ≤ ε * ‖Real.log N‖ at hN
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn,
    abs_of_nonneg (Real.log_natCast_nonneg _)] using hN

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eulerSize_sublog

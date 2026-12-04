import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.LogDeriv

open Complex Filter Set
open scoped Topology

namespace LiLiuRemoteZeta

private lemma analyticAt_logDeriv_regular :
    AnalyticAt ℂ (logDeriv riemannZeta₁) 1 := by
  have h := differentiable_riemannZeta₁.analyticAt (1 : ℂ)
  exact h.deriv.div h (by simp)

/-- Removing the double pole leaves the derivative of the regular factor's logarithmic derivative. -/
theorem deriv_logDeriv_sub_pole_eq :
    (fun z : ℂ => deriv (logDeriv riemannZeta) z - 1 / (z - 1)^2) =ᶠ[𝓝[≠] 1]
      deriv (logDeriv riemannZeta₁) := by
  have he : logDeriv riemannZeta =ᶠ[𝓝[≠] 1] fun z => -(z - 1)⁻¹ + logDeriv riemannZeta₁ z :=
    log_deriv_riemannZeta_eq_neg_inv_sub_add
  filter_upwards [he.nhdsNE_deriv,
    analyticAt_logDeriv_regular.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with z hz ha hne
  have hs : z - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hd := (((hasDerivAt_id' z).sub_const (1 : ℂ)).inv hs).neg.add
    ha.differentiableAt.hasDerivAt
  change HasDerivAt (fun s : ℂ => -(s - 1)⁻¹ + logDeriv riemannZeta₁ s) _ z at hd
  rw [hz, hd.deriv]
  simp [field]

/-- The pole-subtracted expression has a finite limit even for complex approaches to one. -/
theorem deriv_logDeriv_sub_pole_tendsto :
    Tendsto (fun z : ℂ => deriv (logDeriv riemannZeta) z - 1 / (z - 1)^2)
      (𝓝[≠] 1) (𝓝 (deriv (logDeriv riemannZeta₁) 1)) :=
  (analyticAt_logDeriv_regular.deriv.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' deriv_logDeriv_sub_pole_eq.symm

/-- On the positive real axis the extra factor of displacement forces the remainder to zero. -/
theorem mul_deriv_logDeriv_sub_pole_tendsto :
    Tendsto (fun w : ℝ => (w : ℂ) *
      (deriv (logDeriv riemannZeta) (1 + (w : ℂ)) - 1 / (w : ℂ)^2)) (𝓝[>] 0) (𝓝 0) := by
  have hw : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hp : Tendsto (fun w : ℝ => 1 + (w : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hw.const_add (1 : ℂ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw'
    have hn : (w : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < w from hw'))
    simpa using hn
  simpa [Function.comp_def] using hw.mul (deriv_logDeriv_sub_pole_tendsto.comp hp)

end LiLiuRemoteZeta

#print axioms LiLiuRemoteZeta.deriv_logDeriv_sub_pole_eq
#print axioms LiLiuRemoteZeta.deriv_logDeriv_sub_pole_tendsto
#print axioms LiLiuRemoteZeta.mul_deriv_logDeriv_sub_pole_tendsto

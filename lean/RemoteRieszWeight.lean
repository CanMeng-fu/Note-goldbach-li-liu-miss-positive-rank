import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.MellinTransform
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set

namespace LiLiuRemoteRiesz

/-- The quadratic Riesz weight on the closed unit interval, extended by zero. -/
def rieszWeight (t : ℝ) : ℂ := (Icc (0 : ℝ) 1).indicator (fun x => (1-(x : ℂ))^2) t

theorem integral_riesz_interval {z : ℂ} (hz : 0 < z.re) :
    (∫ t in (0 : ℝ)..1, (t : ℂ)^(z-1) * (1-(t : ℂ))^2) = 2 / (z*(z+1)*(z+2)) := by
  have h := Complex.betaIntegral_eval_nat_add_one_right hz 2
  norm_num [Complex.betaIntegral, Finset.prod_range_succ, Nat.factorial] at h
  exact h

private lemma weighted_indicator (z : ℂ) :
    (fun t : ℝ => (t : ℂ)^(z-1) * rieszWeight t) =
      (Icc (0 : ℝ) 1).indicator (fun t => (t : ℂ)^(z-1) * (1-(t : ℂ))^2) := by
  funext t
  exact (indicator_mul_right _ (fun t : ℝ => (t : ℂ)^(z-1)) _).symm

private lemma window : Ioi (0 : ℝ) ∩ Icc 0 1 = Ioc 0 1 := by
  ext t
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.le,h.2⟩⟩

theorem mellinConvergent_rieszWeight {z : ℂ} (hz : 0 < z.re) : MellinConvergent rieszWeight z := by
  change IntegrableOn (fun t : ℝ => (t : ℂ)^(z-1) * rieszWeight t) (Ioi 0)
  rw [weighted_indicator, integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet,
    inter_comm, window]
  have h := (Complex.betaIntegral_convergent hz (by norm_num : 0 < (3 : ℂ).re)).1
  norm_num at h
  exact h

theorem integral_riesz_Ioi {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, (t : ℂ)^(z-1) * rieszWeight t) = 2 / (z*(z+1)*(z+2)) := by
  rw [weighted_indicator, setIntegral_indicator measurableSet_Icc, window,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact integral_riesz_interval hz

theorem mellin_rieszWeight {z : ℂ} (hz : 0 < z.re) :
    mellin rieszWeight z = 2 / (z*(z+1)*(z+2)) := integral_riesz_Ioi hz

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.integral_riesz_interval
#print axioms LiLiuRemoteRiesz.mellinConvergent_rieszWeight
#print axioms LiLiuRemoteRiesz.mellin_rieszWeight

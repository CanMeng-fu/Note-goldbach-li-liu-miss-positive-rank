import Mathlib.MeasureTheory.Measure.Portmanteau

namespace LiLiuRemoteMoment

open Filter MeasureTheory
open scoped Topology

/-- Weak convergence of finite measures gives convergence on every set whose
frontier has zero mass under the nonzero limit measure. -/
theorem finiteMeasure_tendsto_cut {Ω ι : Type*} [Nonempty Ω]
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {l : Filter ι} {μs : ι → FiniteMeasure Ω} {μ : FiniteMeasure Ω}
    (h : Tendsto μs l (𝓝 μ)) (hμ : μ ≠ 0) {E : Set Ω} (hE : μ (frontier E) = 0) :
    Tendsto (fun i => μs i E) l (𝓝 (μ E)) := by
  obtain ⟨hn, hm⟩ := (FiniteMeasure.tendsto_normalize_iff_tendsto hμ).mpr h
  have hz : μ.normalize (frontier E) = 0 := by
    rw [μ.normalize_eq_of_ne_zero hμ, hE, mul_zero]
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hn hz
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hm.mul hp

/-- The same limit in the ordinary (extended nonnegative real) measure API. -/
theorem finiteMeasure_tendsto_toMeasure_cut {Ω ι : Type*} [Nonempty Ω]
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {l : Filter ι} {μs : ι → FiniteMeasure Ω} {μ : FiniteMeasure Ω}
    (h : Tendsto μs l (𝓝 μ)) (hμ : μ ≠ 0) {E : Set Ω} (hE : (μ : Measure Ω) (frontier E) = 0) :
    Tendsto (fun i => (μs i : Measure Ω) E) l (𝓝 ((μ : Measure Ω) E)) := by
  have hh := finiteMeasure_tendsto_cut h hμ ((μ.null_iff_toMeasure_null _).mpr hE)
  simpa only [Function.comp_def, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
    ENNReal.continuous_coe.continuousAt.tendsto.comp hh

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.finiteMeasure_tendsto_cut
#print axioms LiLiuRemoteMoment.finiteMeasure_tendsto_toMeasure_cut

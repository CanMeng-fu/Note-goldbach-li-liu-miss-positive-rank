import RemoteMomentCut
import RemotePrimeMeasure
import RemoteFiniteCut

open MeasureTheory Filter Set Real
open scoped Topology
namespace LiLiuRemoteMoment

/-- The true coprime Mangoldt-square sample below n < N^a has the limiting
tilted mass assigned to log n / log N < a, for every positive cutoff a. -/
theorem prime_cut_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, if Real.log n / Real.log N < a then atomMass N n else 0)
      atTop (𝓝 (modelMeasure.real (Ioi (expCoordinate a)))) := by
  let μ : FiniteMeasure UnitSegment := ⟨modelMeasure, inferInstance⟩
  have hn : μ ≠ 0 := by
    intro h
    have eq := congrArg (fun v : FiniteMeasure UnitSegment => (v:Measure UnitSegment) univ) h
    change modelMeasure univ = (0 : Measure UnitSegment) univ at eq
    simp at eq
  have h := finiteMeasure_tendsto_toMeasure_cut prime_measure_tendsto hn (model_frontier_cut a ha)
  have hh : Tendsto (fun N => (primeMeasure N).real (Ioi (expCoordinate a))) atTop
      (𝓝 (modelMeasure.real (Ioi (expCoordinate a)))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top modelMeasure _)).tendsto.comp h
  exact hh.congr (fun N => prime_measure_cut_eq N a ha)

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.prime_cut_limit

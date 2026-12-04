import RemoteMomentModel

noncomputable section
open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology
namespace LiLiuRemoteMoment

/-- The sharp cutoff log n / log N < a is a continuity set for the limiting measure. -/
theorem model_frontier_cut (a : ℝ) (ha : 0 < a) :
    modelMeasure (frontier (Ioi (expCoordinate a))) = 0 := by
  have hnon : (Ioi (expCoordinate a)).Nonempty := by
    use (⟨1, by norm_num, by norm_num⟩ : UnitSegment)
    change Real.exp (-(max a 0)) < 1
    rw [max_eq_left ha.le,Real.exp_lt_one_iff]; linarith
  rw [frontier_Ioi' hnon,modelMeasure,
    Measure.map_apply continuous_expCoordinate.measurable (measurableSet_singleton _)]
  have he : expCoordinate ⁻¹' {expCoordinate a} = {a} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff]
    constructor
    · intro h
      have hz := congrArg (fun z : UnitSegment => (z:ℝ)) h
      change Real.exp (-max x 0) = Real.exp (-max a 0) at hz
      replace hz := Real.exp_injective hz
      rw [neg_inj,max_eq_left ha.le] at hz
      by_cases hx : 0 ≤ x
      · simpa [max_eq_left hx] using hz
      · rw [max_eq_right (le_of_not_ge hx)] at hz; linarith
    · rintro rfl; rfl
  rw [he]
  unfold gammaMeasure
  exact measure_singleton _

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.model_frontier_cut

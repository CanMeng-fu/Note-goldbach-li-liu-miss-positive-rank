import RemoteMomentModel
import RemoteMomentIntegral

open MeasureTheory ProbabilityTheory Set

namespace LiLiuRemoteMoment

private lemma gamma_two_tail {a : ℝ} (ha : 0 ≤ a) :
    (gammaMeasure 2 1).real (Ioi a) = (a + 1) * Real.exp (-a) := by
  have hpdf (x : ℝ) (hx : x ∈ Ioi a) : gammaPDFReal 2 1 x = x * Real.exp (-x) := by
    have hx0 : 0 ≤ x := le_trans ha hx.le
    norm_num [gammaPDFReal, hx0, Real.Gamma_add_one]
  calc
    _ = ∫ x in Ioi a, gammaPDFReal 2 1 x := by
      rw [measureReal_def, gammaMeasure, withDensity_apply _ measurableSet_Ioi]
      refine (integral_eq_lintegral_of_nonneg_ae ?_ ?_).symm
      · exact .of_forall (gammaPDFReal_nonneg (by norm_num) (by norm_num))
      · exact (measurable_gammaPDFReal 2 1).aestronglyMeasurable
    _ = ∫ x in Ioi a, x * Real.exp (-x) := setIntegral_congr_fun measurableSet_Ioi hpdf
    _ = _ := by
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal]
      simpa [Complex.ofReal_exp, mul_comm] using
        integral_moment_Ioi (u := 1) (by norm_num) ha

/-- The mass above the compactified cutoff is the Gamma(2,1) mass below its preimage. -/
theorem model_cut_value (a : ℝ) (ha : 0 < a) :
    modelMeasure.real (Ioi (expCoordinate a)) = 1 - (a + 1) * Real.exp (-a) := by
  let _ : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have hpre : expCoordinate ⁻¹' Ioi (expCoordinate a) = Iio a := by
    ext x
    change Real.exp (-max a 0) < Real.exp (-max x 0) ↔ x < a
    simp [max_eq_left ha.le, max_lt_iff, ha]
  have hpt : gammaMeasure 2 1 {a} = 0 := by
    unfold gammaMeasure
    exact measure_singleton a
  calc
    _ = (gammaMeasure 2 1).real (Iio a) := by
      rw [measureReal_def, modelMeasure, Measure.map_apply continuous_expCoordinate.measurable
        measurableSet_Ioi, hpre, measureReal_def]
    _ = (gammaMeasure 2 1).real (Ioi a)ᶜ := by
      rw [compl_Ioi]
      exact measureReal_congr (Iio_ae_eq_Iic' hpt)
    _ = 1 - (gammaMeasure 2 1).real (Ioi a) := probReal_compl_eq_one_sub measurableSet_Ioi
    _ = _ := by rw [gamma_two_tail ha.le]

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.model_cut_value

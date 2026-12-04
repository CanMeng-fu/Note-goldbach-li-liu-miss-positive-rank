import RemoteMomentModel
import RemoteMomentIntegral

noncomputable section
open MeasureTheory Set ProbabilityTheory

namespace LiLiuRemoteMoment

def tiltWeight (u : ℂ) (z : UnitSegment) : ℂ := ((z : ℝ) : ℂ) ^ (u - 1)

theorem continuous_tiltWeight {u : ℂ} (hu : 1 < u.re) : Continuous (tiltWeight u) :=
  (Complex.continuous_ofReal_cpow_const (y := u - 1) (by simpa using sub_pos.mpr hu)).comp
    continuous_subtype_val

theorem tiltWeight_expCoordinate (u : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    tiltWeight u (expCoordinate t) = Complex.exp (-(u - 1) * (t : ℂ)) := by
  change ((Real.exp (-max t 0) : ℝ) : ℂ) ^ (u - 1) = _
  rw [max_eq_left ht, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp, Complex.ofReal_neg]
  congr 1
  ring

private lemma expCoordinate_lt {a : ℝ} (ha : 0 < a) (t : ℝ) :
    expCoordinate a < expCoordinate t ↔ t < a := by
  change Real.exp (-max a 0) < Real.exp (-max t 0) ↔ t < a
  simp [Real.exp_lt_exp, max_eq_left ha.le, max_lt_iff, ha]

theorem integral_tiltWeight_model_Ioi {u : ℂ} (hu : 1 < u.re) {a : ℝ} (ha : 0 < a) :
    (∫ z in Ioi (expCoordinate a), tiltWeight u z ∂modelMeasure) =
      ∫ t in (0 : ℝ)..a, (t : ℂ) * Complex.exp (-u * t) := by
  rw [← integral_indicator measurableSet_Ioi, modelMeasure,
    integral_map continuous_expCoordinate.measurable.aemeasurable
      (((continuous_tiltWeight hu).measurable.indicator measurableSet_Ioi).aestronglyMeasurable)]
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal 2 1).ennreal_ofReal) (.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le ha.le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  have hm : expCoordinate t ∈ Ioi (expCoordinate a) ↔ t < a := expCoordinate_lt ha t
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) _)]
  by_cases ht : 0 < t
  · by_cases hta : t < a
    · rw [indicator_of_mem (hm.mpr hta), indicator_of_mem (show t ∈ Ioo 0 a from ⟨ht, hta⟩),
        tiltWeight_expCoordinate u ht.le]
      have hpdf : gammaPDFReal 2 1 t = t * Real.exp (-t) := by
        norm_num [gammaPDFReal, ht.le, Real.Gamma_two]
      rw [hpdf, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
        mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    · simp [indicator_of_notMem (mt hm.mp hta),
        indicator_of_notMem (show t ∉ Ioo 0 a from fun h => hta h.2)]
  · rcases (not_lt.mp ht).lt_or_eq with hneg | rfl
    · simp [gammaPDFReal, not_le.mpr hneg,
        indicator_of_notMem (show t ∉ Ioo 0 a from fun h => ht h.1)]
    · norm_num [gammaPDFReal, Set.indicator_of_notMem (show (0 : ℝ) ∉ Ioo 0 a by simp)]

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.integral_tiltWeight_model_Ioi

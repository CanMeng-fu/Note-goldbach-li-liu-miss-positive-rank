import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib

noncomputable section
open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology
namespace LiLiuRemoteMoment

abbrev UnitSegment := Set.Icc (0:ℝ) 1

/-- On the support of the gamma measure this coordinate is exp(-x). -/
def expCoordinate (x : ℝ) : UnitSegment :=
  ⟨Real.exp (-(max x 0)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by grind)⟩

lemma continuous_expCoordinate : Continuous expCoordinate :=
  Continuous.subtype_mk (by fun_prop) _

def modelMeasure : Measure UnitSegment :=
  Measure.map expCoordinate (gammaMeasure 2 1)

instance : IsProbabilityMeasure modelMeasure := by
  let _ : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  unfold modelMeasure
  constructor
  rw [Measure.map_apply continuous_expCoordinate.measurable MeasurableSet.univ,preimage_univ,measure_univ]

private lemma gamma_pdf_integral (r : ℝ) (hr : 0 < r) :
    ∫ x : ℝ, gammaPDFReal 2 r x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall (gammaPDFReal_nonneg (by norm_num) hr)) (measurable_gammaPDFReal 2 r).aestronglyMeasurable]
  change (∫⁻ x, gammaPDF 2 r x).toReal = 1
  rw [lintegral_gammaPDF_eq_one (by norm_num) hr]
  simp

private lemma gamma_pdf_one_mul (m : ℕ) (x : ℝ) :
    gammaPDFReal 2 1 x * ((expCoordinate x:ℝ)^m) =
      1/((m:ℝ)+1)^2 * gammaPDFReal 2 ((m:ℝ)+1) x := by
  by_cases hx : 0 ≤ x
  · have hr : (m:ℝ)+1 ≠ 0 := by positivity
    simp only [gammaPDFReal,ite_eq_left hx,one_rpow,one_mul,expCoordinate,max_eq_left hx]
    rw [← Real.exp_nat_mul,show -(((m:ℝ)+1)*x) = -x+(m:ℝ)* -x by ring,Real.exp_add]
    norm_num [Real.Gamma_add_one,hr]
    field_simp
  · simp [gammaPDFReal,hx]

/-- The compactified density x exp(-x) dx has moments 1/(m+1)^2. -/
theorem model_moment (m : ℕ) :
    (∫ z : UnitSegment, (z:ℝ)^m ∂modelMeasure) = 1/((m:ℝ)+1)^2 := by
  rw [modelMeasure,integral_map continuous_expCoordinate.measurable.aemeasurable
    (by fun_prop : Continuous (fun z : UnitSegment => (z:ℝ)^m)).aestronglyMeasurable]
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal 2 1).ennreal_ofReal) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by norm_num : (0:ℝ)<2)
    (by norm_num : (0:ℝ)<1) _),smul_eq_mul,gamma_pdf_one_mul,integral_const_mul,
    gamma_pdf_integral _ (by positivity : 0 < (m:ℝ)+1),mul_one]

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.model_moment

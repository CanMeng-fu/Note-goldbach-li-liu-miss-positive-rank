import RemoteMomentModel
import RemoteShortMellin
import RemoteMomentLimit
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
open MeasureTheory Real Filter Set LiLiuRemotePole
open scoped Topology
namespace LiLiuRemoteMoment

def atom (N n : ℕ) := expCoordinate (Real.log n/Real.log N)
def atomMass (N n : ℕ) : ℝ := shortWeight N 1 n/(Real.log N)^2
def primeMeasure (N : ℕ) : Measure UnitSegment :=
  Measure.sum fun n => ENNReal.ofReal (atomMass N n) • Measure.dirac (atom N n)

lemma atomMass_nonneg (N n : ℕ) : 0 ≤ atomMass N n :=
  div_nonneg (shortWeight_nonneg N 1 n) (sq_nonneg _)

lemma atomMass_summable (N : ℕ) : Summable (atomMass N) := by
  by_cases hn : 2 ≤ N
  · exact (shortWeight_summable hn (by norm_num : (0:ℝ)<1)).div_const _
  · have hlog : Real.log N = 0 := by
      rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl <;> simp
    have hz : atomMass N = fun _ => 0 := by funext n; simp [atomMass,hlog]
    rw [hz]
    exact summable_zero

instance (N : ℕ) : IsFiniteMeasure (primeMeasure N) := by
  constructor
  unfold primeMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simpa only [smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one] using (atomMass_summable N).tsum_ofReal_lt_top

lemma prime_moment_eq (N m : ℕ) :
    (∫ z : UnitSegment, (z:ℝ)^m ∂primeMeasure N) =
      (∑' n, shortWeight N ((m:ℝ)+1) n) / (Real.log N)^2 := by
  unfold primeMeasure
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), ← tsum_div_const]
  apply tsum_congr
  intro n
  rw [ENNReal.toReal_ofReal (atomMass_nonneg N n),smul_eq_mul]
  have hn : 0 ≤ Real.log n / Real.log N :=
    div_nonneg (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg N)
  simp only [atomMass,atom,expCoordinate,max_eq_left hn,shortWeight]
  split_ifs
  · rw [← Real.exp_nat_mul,show -((m:ℝ)+1)*(Real.log n / Real.log N) =
      -(1:ℝ)*(Real.log n / Real.log N)+(m:ℝ)* -(Real.log n / Real.log N) by ring,
      Real.exp_add]
    ring
  · simp

theorem prime_moment_tendsto (m : ℕ) :
    Tendsto (fun N => ∫ z : UnitSegment, (z:ℝ)^m ∂primeMeasure N) atTop
      (𝓝 (∫ z : UnitSegment, (z:ℝ)^m ∂modelMeasure)) := by
  simp_rw [prime_moment_eq,model_moment]
  exact shortWeight_normalized_tendsto (c := (m:ℝ)+1) (by positivity)

def primeFinite (N : ℕ) : FiniteMeasure UnitSegment := ⟨primeMeasure N, inferInstance⟩
def modelFinite : FiniteMeasure UnitSegment := ⟨modelMeasure, inferInstance⟩

theorem prime_measure_tendsto : Tendsto primeFinite atTop (𝓝 modelFinite) :=
  LiLiuRemoteMoments.finiteMeasure_tendsto_of_moments primeFinite modelFinite prime_moment_tendsto

theorem prime_measure_cut_eq (N : ℕ) (a : ℝ) (ha : 0 < a) :
    (primeMeasure N).real (Ioi (expCoordinate a)) =
      ∑' n : ℕ, if Real.log n / Real.log N < a then atomMass N n else 0 := by
  let E := Ioi (expCoordinate a)
  have h (n : ℕ) : atom N n ∈ E ↔ Real.log n / Real.log N < a := by
    change Real.exp (-max a 0) < Real.exp (-max (Real.log n / Real.log N) 0) ↔ _
    rw [Real.exp_lt_exp,neg_lt_neg_iff,max_eq_left ha.le,
      max_eq_left (div_nonneg (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg N))]
  change (primeMeasure N).real E = _
  rw [← integral_indicator_one isOpen_Ioi.measurableSet]
  unfold primeMeasure
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro n
  rw [ENNReal.toReal_ofReal (atomMass_nonneg N n)]
  change atomMass N n • E.indicator 1 (atom N n) = _
  by_cases hn : Real.log n / Real.log N < a
  · rw [indicator_of_mem ((h n).mpr hn),ite_eq_left hn]; simp
  · rw [indicator_of_notMem (fun hmem => hn ((h n).mp hmem)),ite_eq_right hn]; simp

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.prime_moment_tendsto
#print axioms LiLiuRemoteMoment.prime_measure_tendsto
#print axioms LiLiuRemoteMoment.prime_measure_cut_eq

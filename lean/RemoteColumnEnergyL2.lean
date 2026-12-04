import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

noncomputable section
open MeasureTheory

namespace LiLiuRemoteSelberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A column weighted by the square root of the Cauchy density. -/
def cauchyWeightedColumn (f : ℝ → E) (t : ℝ) : E :=
  (((Real.sqrt (1+t^2))⁻¹ : ℝ) : ℂ) • f t

private theorem weighted_column_pointwise_sq (f : ℝ → E) (t : ℝ) :
    ‖cauchyWeightedColumn f t‖^2 = ‖f t‖^2 / (1+t^2) := by
  rw [cauchyWeightedColumn, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]

theorem weighted_column_memLp {f : ℝ → E} (hf : Continuous f)
    (h : Integrable (fun t => ‖f t‖^2 / (1+t^2))) :
    MemLp (cauchyWeightedColumn f) 2 volume := by
  have hcont : Continuous (cauchyWeightedColumn f) := by
    unfold cauchyWeightedColumn
    have hn (t : ℝ) : Real.sqrt (1+t^2) ≠ 0 := by positivity
    fun_prop (disch := exact hn)
  apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
  simpa only [weighted_column_pointwise_sq] using h

theorem weighted_column_L2_norm_sq {f : ℝ → E}
    (hm : MemLp (cauchyWeightedColumn f) 2 volume) :
    ‖hm.toLp (cauchyWeightedColumn f)‖^2 = ∫ t : ℝ, ‖f t‖^2 / (1+t^2) := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, weighted_column_pointwise_sq]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun t => by positivity

theorem weighted_synthesis_norm_sq {r : ℕ} (F : Fin r → ℝ → E)
    (hF : ∀ j, MemLp (cauchyWeightedColumn (F j)) 2 volume) (z : Fin r → ℂ) :
    ‖∑ j, z j • (hF j).toLp (cauchyWeightedColumn (F j))‖^2 =
      ∫ t : ℝ, ‖∑ j, z j • F j t‖^2 / (1+t^2) := by
  let A (j : Fin r) := (hF j).toLp (cauchyWeightedColumn (F j))
  let U := ∑ j, z j • A j
  let g (t : ℝ) := ∑ j, z j • F j t
  have hj (j : Fin r) : ∀ᵐ t : ℝ, (z j • A j) t = z j • cauchyWeightedColumn (F j) t := by
    filter_upwards [Lp.coeFn_smul (z j) (A j), (hF j).coeFn_toLp] with t hsm hrep
    change (z j • A j) t = z j • A j t at hsm
    change A j t = _ at hrep
    rw [hsm,hrep]
  have hrow : ⇑U =ᵐ[volume] cauchyWeightedColumn g := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => z j • A j),
      ae_all_iff.mpr hj] with t hsum ht
    change U t = ∑ j, (z j • A j) t at hsum
    rw [hsum]
    simp_rw [ht]
    dsimp only [cauchyWeightedColumn,g]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hg : MemLp (cauchyWeightedColumn g) 2 volume := MemLp.ae_eq hrow (Lp.memLp U)
  have hU : U = hg.toLp (cauchyWeightedColumn g) := Lp.ext (hrow.trans hg.coeFn_toLp.symm)
  change ‖U‖^2 = _
  rw [hU, weighted_column_L2_norm_sq]

theorem weighted_synthesis_integrable {r : ℕ} (F : Fin r → ℝ → E)
    (hF : ∀ j, MemLp (cauchyWeightedColumn (F j)) 2 volume) (z : Fin r → ℂ) :
    Integrable (fun t : ℝ => ‖∑ j, z j • F j t‖^2 / (1+t^2)) := by
  let g (t : ℝ) := ∑ j, z j • F j t
  have heq : cauchyWeightedColumn g =
      fun t => ∑ j, z j • cauchyWeightedColumn (F j) t := by
    funext t
    dsimp only [cauchyWeightedColumn,g]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hg : MemLp (cauchyWeightedColumn g) 2 volume := by
    rw [heq]
    exact memLp_finsetSum Finset.univ (f := fun j => z j • cauchyWeightedColumn (F j))
      (fun j _ => (hF j).const_smul (z j))
  simpa only [weighted_column_pointwise_sq,g] using
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.weighted_column_memLp
#print axioms LiLiuRemoteSelberg.weighted_column_L2_norm_sq
#print axioms LiLiuRemoteSelberg.weighted_synthesis_norm_sq
#print axioms LiLiuRemoteSelberg.weighted_synthesis_integrable

import RemoteMovingCut
import RemoteWeightedCut
import RemoteTiltModel
import RemoteStripKernel

noncomputable section
open MeasureTheory Set Filter Complex ConditionalGoldbach LiLiuRemotePole
open scoped Topology ComplexConjugate
namespace LiLiuRemoteMoment

def shortDiagonal (N : ℕ) (u : ℂ) : ℂ :=
  ∑' n, if 2*n < N then (atomMass N n:ℂ)*tiltWeight u (atom N n) else 0

private lemma prime_integral_eq {N : ℕ} (hN : 2 ≤ N) (u : ℂ) :
    (∫ z in Ioi (expCoordinate 1), tiltWeight u z ∂primeMeasure N) =
      ∑' n, if n < N then (atomMass N n:ℂ)*tiltWeight u (atom N n) else 0 := by
  rw [← integral_indicator measurableSet_Ioi,primeMeasure,
    integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro n
  rw [ENNReal.toReal_ofReal (atomMass_nonneg N n)]
  by_cases hzero : n=0
  · subst n; simp [atomMass,LiLiuRemotePole.shortWeight,mangoldt]
  have ln : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hx : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hnN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hem : atom N n ∈ Ioi (expCoordinate 1) ↔ n < N := by
    change Real.exp (-max 1 0) < Real.exp (-max (Real.log n/Real.log N) 0) ↔ _
    rw [Real.exp_lt_exp,neg_lt_neg_iff,max_eq_left (by norm_num : (0:ℝ)≤1),
      max_eq_left (div_nonneg (Real.log_natCast_nonneg n) ln.le),
      div_lt_one ln,Real.log_lt_log_iff hx hnN,Nat.cast_lt]
  by_cases hn : n < N
  · rw [indicator_of_mem (hem.mpr hn),ite_eq_left hn]; rfl
  · rw [indicator_of_notMem (fun hm => hn (hem.mp hm)),ite_eq_right hn,smul_zero]

theorem short_diagonal_limit (u : ℂ) (hu : 1 < u.re) :
    Tendsto (fun N => shortDiagonal N u) atTop
      (𝓝 (1/u^2 - Complex.exp (-u)*(1/u+1/u^2))) := by
  let f : C(UnitSegment, ℂ) := ⟨tiltWeight u,continuous_tiltWeight hu⟩
  have h := LiLiuRemoteMoments.setIntegral_tendsto_complex prime_measure_tendsto
    measurableSet_Ioi (model_frontier_cut 1 (by norm_num)) f
  change Tendsto (fun N => ∫ z in Ioi (expCoordinate 1), tiltWeight u z ∂primeMeasure N)
    atTop (𝓝 (∫ z in Ioi (expCoordinate 1), tiltWeight u z ∂modelMeasure)) at h
  rw [integral_tiltWeight_model_Ioi hu (by norm_num),integral_moment_zero_one (by linarith : 0<u.re)] at h
  have hh := h.congr' ((eventually_ge_atTop (2:ℕ)).mono (fun N hn => prime_integral_eq hn u))
  have small (N n : ℕ) : ‖tiltWeight u (atom N n)‖ ≤ 1 := by
    let t := Real.log n/Real.log N
    have ht : 0 ≤ t := div_nonneg (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg N)
    change ‖tiltWeight u (expCoordinate t)‖ ≤ 1
    rw [tiltWeight_expCoordinate u ht,Complex.norm_exp,Real.exp_le_one_iff]
    simp [Complex.mul_re]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) ht]
  have he := (weighted_cut_diff_tendsto (fun N n => tiltWeight u (atom N n)) small).add hh
  rw [zero_add] at he
  exact he.congr (fun N => by simp [shortDiagonal])

/-- Deterministic part left after the short prime-square Gram has been subtracted,
at the original strip width, for arbitrary fixed complex offsets. -/
theorem short_deficit_limit (γ : ℝ) (a b : ℂ) (hu : 1 < (a+b).re) :
    Tendsto (fun N => (diagonalSeries N (stripWidth N (a+b)) +
      continuedModel N (line 0 γ+stripWidth N a) (conj (line 0 γ)+stripWidth N b))/
      (Real.log N:ℂ)^2-shortDiagonal N (a+b)) evenAtTop (𝓝 (Complex.exp (-(a+b))/(a+b))) := by
  have h := (strip_matrix_entry_limit γ a b (by linarith)).sub
    ((short_diagonal_limit (a+b) hu).mono_left (show evenAtTop ≤ atTop from inf_le_left))
  convert h using 2
  ring

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.short_diagonal_limit
#print axioms LiLiuRemoteMoment.short_deficit_limit

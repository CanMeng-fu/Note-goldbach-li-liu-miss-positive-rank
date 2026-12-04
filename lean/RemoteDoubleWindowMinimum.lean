import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

noncomputable section
open Finset Set MeasureTheory

namespace LiLiuRemoteSelberg

/-- One common height controls the sum of all entries by its double-window
average over differences of heights. -/
theorem exists_double_window_minimum {r : ℕ} (f : Fin r → Fin r → ℝ → ℝ)
    (hf : ∀ i j, Continuous (f i j)) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Set.Icc (-T) T, T^2*(∑ i,∑ j,f i j t) ≤
      ∑ i,∑ j, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, f i j (u-v) := by
  let F (t : ℝ) := ∑ i,∑ j,f i j t
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => hf i j
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -T ≤ T)) hF.continuousOn
  refine ⟨t,ht,?_⟩
  let G (i j : Fin r) (u : ℝ) := ∫ v in (0:ℝ)..T, f i j (u-v)
  have hG (i j : Fin r) : Continuous (G i j) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (hf i j).comp (continuous_fst.sub continuous_snd)
  have hsv (u : ℝ) (i j : Fin r) : Continuous (fun v => f i j (u-v)) :=
    (hf i j).comp (continuous_const.sub continuous_id)
  have hinner (u : ℝ) (hu : u ∈ Set.Icc 0 T) : T*F t ≤ ∑ i,∑ j,G i j u := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=T) hT.le
      (continuous_const.intervalIntegrable _ _)
      ((hF.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      (fun v (hv : v ∈ Set.Icc 0 T) =>
        (isMinOn_iff.mp hmin) (u-v) (by constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]))
    change (∫ _v in (0:ℝ)..T, F t) ≤ ∫ v in (0:ℝ)..T, F (u-v) at h
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
    apply h.trans_eq
    dsimp only [F,G]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum _ fun j _ => hsv u i j).intervalIntegrable _ _)]
    exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum (fun j _ => (hsv u i j).intervalIntegrable _ _)
  have h := intervalIntegral.integral_mono_on (μ:=volume) hT.le (continuous_const.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hG i j).intervalIntegrable _ _)
    hinner
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  change T^2*F t ≤ _
  rw [sq,mul_assoc]
  apply h.trans_eq
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ fun j _ => hG i j).intervalIntegrable _ _)]
  exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum (fun j _ => (hG i j).intervalIntegrable _ _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.exists_double_window_minimum

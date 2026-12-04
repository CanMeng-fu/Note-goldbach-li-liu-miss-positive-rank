import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open Finset MeasureTheory

namespace LiLiuRemoteSelberg

/-- One height in the symmetric interval attains at most the mean of all entries. -/
theorem symmetric_height_minimum {r : ℕ} (f : Fin r → Fin r → ℝ → ℝ)
    (hf : ∀ i j, Continuous (f i j)) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Set.Icc (-T) T, (2*T) * (∑ i, ∑ j, f i j t) ≤
      ∑ i, ∑ j, ∫ u in Set.Icc (-T) T, f i j u := by
  let F (u : ℝ) := ∑ i, ∑ j, f i j u
  have hrow (i : Fin r) : Continuous (fun u => ∑ j, f i j u) :=
    continuous_finsetSum _ fun j _ => hf i j
  have hF : Continuous F := continuous_finsetSum _ fun i _ => hrow i
  have hends : -T ≤ T := by linarith
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hends) hF.continuousOn
  refine ⟨t, ht, ?_⟩
  have hle : (∫ _ in Set.Icc (-T) T, F t) ≤ ∫ u in Set.Icc (-T) T, F u :=
    setIntegral_mono_on continuous_const.integrableOn_Icc hF.integrableOn_Icc
      measurableSet_Icc (isMinOn_iff.mp hmin)
  rw [setIntegral_const, Real.volume_real_Icc_of_le hends, smul_eq_mul, sub_neg_eq_add,
    ← two_mul] at hle
  apply hle.trans_eq
  dsimp only [F]
  rw [integral_finsetSum univ (fun i _ => (hrow i).integrableOn_Icc)]
  exact sum_congr rfl fun i _ => integral_finsetSum univ (fun j _ => (hf i j).integrableOn_Icc)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.symmetric_height_minimum

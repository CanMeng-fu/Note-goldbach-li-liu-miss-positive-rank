import HardyBridge

open MeasureTheory LiLiuPositiveRank

namespace LiLiuHardyBridge

/-- The point-evaluation predicate in the task determines the operator on the
entire space, including directions outside the support of the central tests. -/
theorem frozen_operator_unique {N : ℕ} [NeZero N] (hN : 1 < N) (hg : frozenLocalGRH N)
    (ha : ConditionalGoldbach.alpha N < ConditionalGoldbach.beta)
    {S T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N)}
    (hS : frozenRealizes N S) (hT : frozenRealizes N T) : S = T := by
  have hs := (frozenRealizes_iff_kernel_action hN hg S).mp hS
  have ht := (frozenRealizes_iff_kernel_action hN hg T).mp hT
  have hv {z : ℂ} (hz : StripPoint N z) : S (hardyEvalVector hz) = T (hardyEvalVector hz) := by
    apply ConditionalGoldbach.fourierLaplace_injective_strip ha
    intro s h
    exact (hs s z h hz).trans (ht s z h hz).symm
  have had (w : Lp ℂ 2 (hardyMeasure N)) : S.adjoint w = T.adjoint w := by
    apply ConditionalGoldbach.fourierLaplace_injective_strip ha
    intro z hz
    change hardyEval N (S.adjoint w) z = hardyEval N (T.adjoint w) z
    rw [hardyEval_eq_inner hz, hardyEval_eq_inner hz, S.adjoint_inner_right,
      T.adjoint_inner_right, hv hz]
  ext1 v
  apply ext_inner_left ℂ
  intro w
  rw [← S.adjoint_inner_left, ← T.adjoint_inner_left, had w]

end LiLiuHardyBridge

#print axioms LiLiuHardyBridge.frozen_operator_unique

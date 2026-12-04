import RemoteSchur
import LiLiuPositiveRank

namespace LiLiuRemoteNull
open LiLiuPositiveRank

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- A quantitative mixed estimate, with the exact directionwise near
deficit, suffices for the desired number of genuine positive eigenindices. -/
theorem rank_of_null_block {k : ℕ} (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ)
    (T : H →L[ℂ] H) (hs : T.toLinearMap.IsSymmetric)
    (he : ∀ j, T (basis j) = (μ j : ℂ) • basis j) (hsq : Summable fun j => μ j ^ 2)
    (J : (Fin (2*k) → ℝ) →ₗ[ℝ] H) (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (hnull : ∀ v ∈ W, (inner ℂ v (T v)).re = 0)
    (hortho : ∀ x, ∀ v ∈ W, (inner ℂ (J x) v).re = 0)
    {t : ℝ} (ht : 0 < t) (hgain : ∀ x, (∑ i, x i^2) = 1 →
      t * (t*‖J x‖^2 - (inner ℂ (J x) (T (J x))).re) < ‖W.starProjection (T (J x))‖^2) :
    ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  let A := T.restrictScalars ℝ
  let K := t⁻¹ • (W.starProjection.toLinearMap.comp (A.toLinearMap.comp J))
  apply rank_from_positive_tests basis μ T he hsq (J+K) ht
  intro x hx
  let u := J x
  let v := K x
  have hv : v ∈ W := W.smul_mem _ (W.starProjection_apply_mem _)
  have symm : A.toLinearMap.IsSymmetric := fun y z =>
    congrArg Complex.re (hs y z)
  have opt := schur_identity W A symm u v hv (hnull _ hv) (hortho x v hv) ht
  have vz : v = t⁻¹ • W.starProjection (A u) := rfl
  rw [← vz,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at opt
  have gt := (lt_div_iff₀ ht).mpr (by simpa only [mul_comm] using hgain x hx)
  change t * ‖u+v‖^2 < inner ℝ (u+v) (A (u+v))
  change t*‖u‖^2-inner ℝ u (A u) < ‖W.starProjection (A u)‖^2 / t at gt
  linarith

end LiLiuRemoteNull

#print axioms LiLiuRemoteNull.rank_of_null_block

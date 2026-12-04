import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic

namespace LiLiuRemoteNull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Completing the square on an orthogonal isotropic far block gives both the
exact best gain and the linear choice of far vector attaining that gain. -/
theorem schur_identity (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (T : E →L[ℝ] E) (hs : T.toLinearMap.IsSymmetric) (u v : E) (hv : v ∈ W)
    (hn : inner ℝ v (T v) = 0) (ho : inner ℝ u v = 0) {t : ℝ} (ht : 0 < t) :
    inner ℝ (u+v) (T (u+v)) - t*‖u+v‖^2 =
      inner ℝ u (T u) - t*‖u‖^2 + ‖W.starProjection (T u)‖^2 / t -
        t * ‖v - t⁻¹ • W.starProjection (T u)‖^2 := by
  let z := W.starProjection (T u)
  have hz : inner ℝ (T u) v = inner ℝ z v := by
    have e := W.starProjection_inner_eq_zero (T u) v hv
    rw [inner_sub_left,sub_eq_zero] at e
    exact e
  have hsym : inner ℝ u (T v) = inner ℝ (T u) v := (hs u v).symm
  change _ = _ + ‖z‖^2/t - t*‖v-t⁻¹ • z‖^2
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hn,hsym,hz,
    real_inner_comm (T u) v,hz,norm_add_sq_real,ho,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    real_inner_comm z v]
  field_simp [ht.ne']
  ring

theorem schur_maximizer (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (T : E →L[ℝ] E) (hs : T.toLinearMap.IsSymmetric) (u : E)
    (hn : ∀ v ∈ W, inner ℝ v (T v) = 0) (ho : ∀ v ∈ W, inner ℝ u v = 0)
    {t : ℝ} (ht : 0 < t) :
    ∃ v ∈ W, inner ℝ (u+v) (T (u+v)) - t*‖u+v‖^2 =
      inner ℝ u (T u) - t*‖u‖^2 + ‖W.starProjection (T u)‖^2/t := by
  let v := t⁻¹ • W.starProjection (T u)
  have hv : v ∈ W := W.smul_mem _ (W.starProjection_apply_mem _)
  refine ⟨v,hv,?_⟩
  simpa [v] using schur_identity W T hs u v hv (hn _ hv) (ho _ hv) ht

end LiLiuRemoteNull

#print axioms LiLiuRemoteNull.schur_identity
#print axioms LiLiuRemoteNull.schur_maximizer

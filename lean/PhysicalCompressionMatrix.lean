import PhysicalPositiveIndex

namespace LiLiuDilationBridge

open ConditionalGoldbach LiLiuPositiveRank

/-- The entries use only the excess at two coordinate vectors and their sum. -/
noncomputable def residueMatrix (N d : ℕ) [NeZero N] (t : ℝ) {n : ℕ}
    (F : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    let e := fun i : Fin n => (Pi.single i (1:ℝ) : Fin n → ℝ)
    (residueExcess N d t (F (e i + e j)) - residueExcess N d t (F (e i)) -
      residueExcess N d t (F (e j))) / 2

theorem residueMatrix_spec {N d n : ℕ} [NeZero N] (hd : 0 < d) (he : Even N)
    (hl : Real.exp 10 < (N : ℝ)) (hg : frozenLocalGRH N)
    (F : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (W : ∀ x, FiniteModelWeight (F x)) (t : ℝ) :
    (residueMatrix N d t F).IsHermitian ∧
      ∀ x, dotProduct x ((residueMatrix N d t F).mulVec x) = residueExcess N d t (F x) := by
  obtain ⟨Q, hQ⟩ := exists_residue_quadratic hd he hl hg F W t
  have hpolar (u v : Fin n → ℝ) :
      (Q (u+v) - Q u - Q v)/2 = Q.associated u v := by
    have h := congrArg (fun B : LinearMap.BilinForm ℝ (Fin n → ℝ) => B u v)
      (QuadraticMap.two_nsmul_associated ℝ Q)
    change (2 : ℕ) • Q.associated u v = Q (u+v) - Q u - Q v at h
    rw [two_nsmul] at h
    linarith
  have hmat : residueMatrix N d t F = Q.toMatrix' := by
    ext i j
    simp only [residueMatrix, QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply, ← hQ]
    exact hpolar _ _
  rw [hmat]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr Q.isSymm_toMatrix', ?_⟩
  intro x
  rw [← Matrix.toLinearMap₂'_apply', QuadraticForm.toMatrix', Matrix.toLinearMap₂'_toMatrix']
  exact (QuadraticMap.associated_eq_self_apply ℝ Q x).trans (hQ x)

end LiLiuDilationBridge

#print axioms LiLiuDilationBridge.exists_residue_quadratic
#print axioms LiLiuDilationBridge.residueMatrix_spec

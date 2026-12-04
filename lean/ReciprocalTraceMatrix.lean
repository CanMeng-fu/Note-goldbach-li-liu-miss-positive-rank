import SymmetricTraceTools

namespace LiLiuPositiveRank

open Matrix

/-- The denominator has an inverse on every eigenspace, so the matrix
equation has a unique solution even when B itself is singular. -/
theorem reciprocal_trace_matrix {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {H : ℝ} (hH : 0 < H)
    (hle : ∀ i, hB.eigenvalues i ≤ H) (m : ℕ) :
    let W := (1 - H⁻¹ • B)^m
    (∃! C : Matrix (Fin n) (Fin n) ℝ, (1+W)^2 * C = 1-W) ∧
      ∀ C : Matrix (Fin n) (Fin n) ℝ, (1+W)^2 * C = 1-W →
        C.trace = ∑ i, (1-(1-hB.eigenvalues i/H)^m)/(1+(1-hB.eigenvalues i/H)^m)^2 := by
  intro W
  let U := Unitary.conjStarAlgAut ℝ _ hB.eigenvectorUnitary
  let P := U.toAlgEquiv.toRingEquiv.toRingHom.comp (Matrix.diagonalRingHom (Fin n) ℝ)
  have hB' : P hB.eigenvalues = B := hB.spectral_theorem.symm
  have hscale : P (H⁻¹ • hB.eigenvalues) = H⁻¹ • B := by
    change U (diagonal (H⁻¹ • hB.eigenvalues)) = H⁻¹ • B
    rw [diagonal_smul, map_smul]
    exact congrArg (H⁻¹ • ·) hB'
  let w : Fin n → ℝ := (1 - H⁻¹ • hB.eigenvalues)^m
  have hw : P w = W := by
    dsimp only [w,W]
    rw [map_pow, map_sub, map_one, hscale]
  have hwval (i) : w i = (1 - hB.eigenvalues i/H)^m := by
    simp only [w, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  let a : Fin n → ℝ := (1+w)^2
  let d : Fin n → ℝ := 1-w
  let g : Fin n → ℝ := fun i => (a i)⁻¹
  let c : Fin n → ℝ := fun i => d i / a i
  have apos (i) : 0 < a i := by
    have hnon := pow_nonneg (sub_nonneg.mpr ((div_le_one hH).mpr (hle i))) m
    change 0 < (1+w i)^2
    rw [hwval]
    positivity
  have ha : P a = (1+W)^2 := by simp only [a, map_pow, map_add, map_one, hw]
  have hd : P d = 1-W := by simp only [d, map_sub, map_one, hw]
  have hunit : g*a = 1 := by
    funext i
    exact inv_mul_cancel₀ (apos i).ne'
  have hsol : (1+W)^2 * P c = 1-W := by
    rw [← ha, ← hd, ← map_mul]
    apply congrArg P
    funext i
    change a i * (d i / a i) = d i
    field_simp [(apos i).ne']
  have hinv : P g * (1+W)^2 = 1 := by rw [← ha, ← map_mul, hunit, map_one]
  have huniq (C : Matrix (Fin n) (Fin n) ℝ) (hC : (1+W)^2 * C = 1-W) : C = P c := by
    calc
      C = (P g * (1+W)^2) * C := by rw [hinv, one_mul]
      _ = (P g * (1+W)^2) * P c := by rw [mul_assoc, mul_assoc, hC, hsol]
      _ = P c := by rw [hinv, one_mul]
  refine ⟨⟨P c, hsol, huniq⟩, ?_⟩
  intro C hC
  rw [huniq C hC]
  change (Unitary.conjStarAlgAut ℝ _ hB.eigenvectorUnitary (diagonal c)).trace = _
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  change (1-w i)/(1+w i)^2 = _
  rw [hwval i]

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.reciprocal_trace_matrix

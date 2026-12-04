import ConditionalGoldbach.Proofs.SpectralPerronBounds

open ConditionalGoldbach

namespace LiLiuRemoteSelberg

theorem perronZeroCoefficient_exp_exact (c D : ℝ) {L : ℝ} (hL : 0 < L) :
    perronZeroCoefficient (Real.exp (D*L)) (c/L) =
      (Real.exp (-D*c/2) + Real.exp (-D*c)) / (D*c/2) := by
  have h₁ : D*L/2 * -(c/L) = -D*c/2 := by field_simp
  have h₂ : D*L * -(c/L) = -D*c := by field_simp
  have hd : c/L * (D*L/2) = D*c/2 := by field_simp
  rw [perronZeroCoefficient, Real.rpow_def_of_pos (Real.sqrt_pos.2 (Real.exp_pos _)),
    Real.log_sqrt (Real.exp_pos _).le, Real.log_exp, h₁, ← Real.exp_mul, h₂, hd]

private theorem half_cost_algebra (u v w : ℝ) (hu : 0 < u) (hw : w ≤ v) :
    (v+w)/(u/2) ≤ 4/u*v := by
  calc
    (v+w)/(u/2) ≤ (v+v)/(u/2) := by gcongr
    _ = _ := by field_simp; ring

private theorem half_exp_bound (u : ℝ) (hu : 0 < u) :
    (Real.exp (-u/2) + Real.exp (-u)) / (u/2) ≤ 4/u * Real.exp (-u/2) := by
  apply half_cost_algebra u (Real.exp (-u/2)) (Real.exp (-u)) hu
  apply Real.exp_le_exp.mpr
  linarith only [hu]

theorem perronZeroCoefficient_exp_le {c D L : ℝ} (hc : 0 < c) (hD : 0 < D) (hL : 0 < L) :
    perronZeroCoefficient (Real.exp (D*L)) (c/L) ≤
      4/(D*c) * Real.exp (-D*c/2) := by
  rw [perronZeroCoefficient_exp_exact c D hL]
  simpa only [neg_mul] using half_exp_bound (D*c) (mul_pos hD hc)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.perronZeroCoefficient_exp_exact
#print axioms LiLiuRemoteSelberg.perronZeroCoefficient_exp_le

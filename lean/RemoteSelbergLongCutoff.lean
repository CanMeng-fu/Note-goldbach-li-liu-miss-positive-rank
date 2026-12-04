import ConditionalGoldbach.Proofs.SpectralPerronBounds

noncomputable section
open ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- One power cutoff works for every logarithmic scale at least one. -/
theorem exists_long_cutoff {c : ℝ} (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) (Dmin : ℝ := 1) :
    ∃ D : ℝ, Dmin ≤ D ∧ ∀ {L : ℝ}, 1 ≤ L → 2 ≤ Real.exp (D*L) ∧
      perronZeroCoefficient (Real.exp (D*L)) (c/L) ≤ ε := by
  let D := max (max 1 Dmin) (4/(c*ε))
  have hD : 1 ≤ D := (le_max_left ..).trans (le_max_left ..)
  have hprod : 4 ≤ D*(c*ε) :=
    (div_le_iff₀ (mul_pos hc hε)).mp (le_max_right _ _)
  refine ⟨D,(le_max_right ..).trans (le_max_left ..),?_⟩
  intro L hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hDL : 1 ≤ D*L := one_le_mul_of_one_le_of_one_le hD hL
  have hX : 2 ≤ Real.exp (D*L) := by linarith only [hDL, Real.add_one_le_exp (D*L)]
  refine ⟨hX,?_⟩
  have hs : 1 ≤ Real.sqrt (Real.exp (D*L)) := (Real.one_le_sqrt).mpr (by linarith)
  have hn : -(c/L) ≤ 0 := neg_nonpos.mpr (div_nonneg hc.le hLp.le)
  have ha := Real.rpow_le_one_of_one_le_of_nonpos hs hn
  have hb := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ Real.exp (D*L) by linarith) hn
  have hden : c/L * Real.log (Real.sqrt (Real.exp (D*L))) = c*D/2 := by
    rw [Real.log_sqrt (Real.exp_pos _).le, Real.log_exp]
    field_simp
  unfold perronZeroCoefficient
  rw [hden, div_le_iff₀ (by positivity)]
  linarith only [ha,hb,hprod]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.exists_long_cutoff

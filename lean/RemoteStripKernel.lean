import RemoteStripBaseline
import RemoteStripDiagonal
import RemoteStripArch

noncomputable section
open Filter Set Complex ConditionalGoldbach LiLiuRemoteDiagonal
open scoped Topology ComplexConjugate
namespace LiLiuRemotePole

private lemma model_identity (N : ℕ) (he : Even N) (hn : 0 < N) (s z w : ℂ)
    (hs : s+z=w) (hw : 0 < w.re) :
    w^2*continuedModel N s z =
      -(((singularSeries N:ℂ)*baselineProductR N w)*((Real.pi:ℂ)/N)^w*
        (riemannZeta₁ (1+w)*riemannZeta₁ (1-w)*gammaQuotient s*gammaQuotient z)) := by
  have hnz : w ≠ 0 := fun e => by simp [e] at hw
  unfold continuedModel
  rw [sub_sub,hs,densityEulerProduct_eq_zeta_baseline N he hn hw,
    riemannZeta_eq_inv_sub_mul (show 1+w ≠ 1 by simpa using hnz),
    riemannZeta_eq_inv_sub_mul (show 1-w ≠ 1 by simpa using hnz)]
  simp only [add_sub_cancel_left,sub_sub_cancel_left]
  field_simp

theorem strip_model_limit (γ : ℝ) (a b : ℂ) (hp : 0 < (a+b).re) :
    Tendsto (fun N => (stripWidth N (a+b))^2*continuedModel N
      (line 0 γ+stripWidth N a) (conj (line 0 γ)+stripWidth N b))
      evenAtTop (𝓝 (-Complex.exp (-(a+b)))) := by
  have e : evenAtTop ≤ atTop := inf_le_left
  have h := (((strip_normalized_baseline (a+b) hp).mul
    ((pi_div_cpow_stripWidth_tendsto (a+b)).mono_left e)).mul
      ((strip_arch_tendsto γ a b).mono_left e)).neg
  simp only [one_mul,mul_one] at h
  apply h.congr'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 2] with N hn he
  apply Eq.symm
  apply model_identity N he (by omega) _ _ _ _ (stripWidth_re_pos hn hp)
  have hc : conj (line 0 γ) = -line 0 γ := by simp [line]
  rw [hc]
  unfold stripWidth
  ring

/-- Leading deterministic kernel on clusters of evaluation points on the
scale of the frozen left boundary. The second offset is conjugated by callers. -/
theorem strip_diagonal_plus_model_limit (γ : ℝ) (a b : ℂ) (hp : 0 < (a+b).re) :
    Tendsto (fun N => (stripWidth N (a+b))^2*(diagonalSeries N (stripWidth N (a+b)) +
      continuedModel N (line 0 γ+stripWidth N a) (conj (line 0 γ)+stripWidth N b)))
      evenAtTop (𝓝 (1-Complex.exp (-(a+b)))) := by
  have h := ((strip_diagonal_tendsto_one (a+b) hp).mono_left
    (show evenAtTop ≤ atTop from inf_le_left)).add (strip_model_limit γ a b hp)
  rw [← sub_eq_add_neg] at h
  exact h.congr (fun _ => by simp only [mul_add])

/-- The modulus-normalized matrix entry on this cluster of points. -/
theorem strip_matrix_entry_limit (γ : ℝ) (a b : ℂ) (hp : 0 < (a+b).re) :
    Tendsto (fun N => (diagonalSeries N (stripWidth N (a+b)) +
      continuedModel N (line 0 γ+stripWidth N a) (conj (line 0 γ)+stripWidth N b))/
        (Real.log N:ℂ)^2) evenAtTop (𝓝 ((1-Complex.exp (-(a+b)))/(a+b)^2)) := by
  have hnz : a+b ≠ 0 := fun h => by simp [h] at hp
  apply ((strip_diagonal_plus_model_limit γ a b hp).div_const ((a+b)^2)).congr
  intro N
  unfold stripWidth
  rw [div_pow]
  field_simp [hnz]

end LiLiuRemotePole

#print axioms LiLiuRemotePole.strip_model_limit
#print axioms LiLiuRemotePole.strip_diagonal_plus_model_limit
#print axioms LiLiuRemotePole.strip_matrix_entry_limit

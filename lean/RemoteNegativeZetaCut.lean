import ConditionalGoldbach.Proofs.ZetaTruncation
import ConditionalGoldbach.Definitions.GeometryCore

open ConditionalGoldbach Finset Complex

namespace LiLiuRemoteSelberg

/-- The pole term and the finite sum through Y for negative zeta. -/
noncomputable def negativeZetaCut (Y : ℕ) (w : ℂ) : ℂ :=
  (Y:ℂ)^w/w - ∑ n ∈ Icc 1 Y, (n:ℂ)^(-1+w)

theorem negativeZetaCut_remainder {Y : ℕ} (hY : 1 ≤ Y) {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re < 1) :
    -riemannZeta (1-w) - negativeZetaCut Y w =
      (1-w)*zetaFractionTail (1-w) Y := by
  have hs : 0 < (1-w).re := by simp only [sub_re,one_re]; linarith
  have hs1 : 1-w ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp only [sub_re,one_re] at this
    linarith
  rw [zeta_truncated_formula Y hY hs hs1,negativeZetaCut]
  rw [show -(1-w) = -1+w by ring,show 1-(1-w)=w by ring,
    show 1-w-1 = -w by ring,div_neg]
  ring

/-- The fraction-part remainder is uniform in the height and has explicit constant 4/3. -/
theorem negativeZetaCut_error {Y : ℕ} (hY : 1 ≤ Y) {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re ≤ 1/4) :
    ‖-riemannZeta (1-w) - negativeZetaCut Y w‖ ≤
      (4/3)*(1+‖w‖)*(Y:ℝ)^(-1+w.re) := by
  have hsr : (1-w).re = 1-w.re := by simp
  have hs : 0 < (1-w).re := by rw [hsr]; linarith
  have ht := zetaFractionTail_norm hs (by exact_mod_cast hY : (1:ℝ) ≤ Y)
  have hpow : 0 ≤ (Y:ℝ)^(-1+w.re) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [hsr,show -(1-w.re) = -1+w.re by ring] at ht
  have hb : ‖zetaFractionTail (1-w) Y‖ ≤ (4/3)*(Y:ℝ)^(-1+w.re) := calc
    _ ≤ (Y:ℝ)^(-1+w.re)/(1-w.re) := ht
    _ ≤ (Y:ℝ)^(-1+w.re)/(3/4) :=
      div_le_div_of_nonneg_left hpow (by norm_num) (by linarith)
    _ = _ := by ring
  have hn : ‖(1:ℂ)-w‖ ≤ 1+‖w‖ := by simpa only [norm_one] using norm_sub_le (1:ℂ) w
  rw [negativeZetaCut_remainder hY h0 (by linarith),norm_mul]
  exact (mul_le_mul hn hb (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem negativeZetaCut_line_error {Y : ℕ} (hY : 2 ≤ Y) {σ : ℝ}
    (h0 : 0 < 2*σ) (h1 : 2*σ ≤ 1/4) (T : ℝ) :
    let w := line (2*σ) T
    ‖-riemannZeta (1-w) - ((Y:ℂ)^w/w - ∑ n ∈ Icc 1 Y, (n:ℂ)^(-1+w))‖ ≤
      (4/3)*(1+‖w‖)*(Y:ℝ)^(-1+2*σ) := by
  intro w
  have hw : w.re = 2*σ := by simp [w,line]
  simpa only [negativeZetaCut,hw] using
    negativeZetaCut_error (Y:=Y) (by omega) (w:=w) (hw.symm ▸ h0) (hw.symm ▸ h1)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.negativeZetaCut_remainder
#print axioms LiLiuRemoteSelberg.negativeZetaCut_error
#print axioms LiLiuRemoteSelberg.negativeZetaCut_line_error

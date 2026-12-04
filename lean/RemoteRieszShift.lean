import RemoteRieszContour
import RemoteRieszKernelBound
import RemoteRieszVerticalDecay

noncomputable section
open Complex ConditionalGoldbach MeasureTheory Set LiLiuRemotePole

namespace LiLiuRemoteRiesz

private theorem line_add_line (a b t v : ℝ) :
    line a t + line b v = line (a+b) (t+v) := by
  unfold line
  push_cast
  ring

/-- Uniform modulus-local GRH bound on the right contour, obtained by a shift
to real part minus δ. The sampled logarithmic derivative is at real part 2δ. -/
theorem character_difference_bound {δ X : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1/8) (hX : 1 ≤ X)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hGRH : GRH N) (χ : Character N) (hχ : χ ≠ 1) (t : ℝ) :
    ‖verticalMellin (3/4) (differenceIntegrand X (logDerivative χ) (line (2*δ) t))‖ ≤
      (7168/Real.pi) * X^(-δ) / δ^3 * (Real.log (34*((N:ℝ)*(|t|+2)))+1) := by
  let s := line (2*δ) t
  let f := differenceIntegrand X (logDerivative χ) s
  let C := (224/δ^2)*(Real.log (34*((N:ℝ)*(|t|+2)))+1)
  have hx := zero_lt_one.trans_le hX
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (34*((N:ℝ)*(|t|+2))) := by
    apply Real.log_nonneg
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (abs_nonneg t)]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have grow (x : ℝ) (h : x ∈ Icc (-δ) (3/4)) (v : ℝ) :
      ‖logDerivative χ (s+line x v)-logDerivative χ s‖ ≤ C*(1+|v|) := by
    dsimp only [s]
    rw [line_add_line]
    exact logDerivative_sub_vertical_growth hδ hN hGRH χ hχ
      ⟨by linarith [h.1], by linarith [h.2]⟩ ⟨by linarith, by linarith⟩ t v
  have analytic (z : ℂ) (hz : z.re ∈ Icc (-δ) (3/4)) :
      AnalyticAt ℂ (logDerivative χ) (s+z) := by
    apply logDerivative_analyticAt_of_GRH hGRH χ hχ
    simp only [s, line, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
      zero_mul, sub_self, add_zero]
    linarith [hz.1]
  have hshift := (difference_contour hX (by linarith : -1 < -δ) (neg_ne_zero.mpr hδ.ne')
    (by norm_num : (3/4:ℝ) ≠ 0) (by linarith) analytic hC (fun x hx v _ => grow x hx v)).2
  rw [← hshift]
  let A := X^(-δ)*C*(32/δ)
  have hb (v : ℝ) : ‖f (line (-δ) v)‖ ≤ A*(1/(1+|v|)^2) := by
    have hg := grow (-δ) ⟨le_rfl, by linarith⟩ v
    have hk := norm_kernel_le_of_re hδ (by linarith) (line (-δ) v) (by simp [line])
    simp only [line, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, zero_mul,
      add_zero, zero_add] at hk
    unfold f differenceIntegrand
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      show (line (-δ) v).re = -δ by simp [line]]
    calc
      _ ≤ (X^(-δ)*(C*(1+|v|)))*(32/δ/(1+|v|)^3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hk (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [A]; field_simp
  have hi := norm_integral_le_of_norm_le (integrable_one_div_one_add_abs_sq.const_mul A)
    (Filter.Eventually.of_forall hb)
  rw [integral_const_mul, integral_one_div_one_add_abs_sq] at hi
  change ‖(2*(Real.pi:ℂ))⁻¹ * ∫ v : ℝ, f (line (-δ) v)‖ ≤ _
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans
  dsimp [A, C]
  apply le_of_eq
  field_simp
  ring

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.character_difference_bound

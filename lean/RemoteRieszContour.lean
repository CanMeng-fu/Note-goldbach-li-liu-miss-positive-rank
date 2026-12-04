import ConditionalGoldbach.Proofs.MellinModelShift
import ConditionalGoldbach.Proofs.LFunctionDomain

noncomputable section
open Complex ConditionalGoldbach MeasureTheory Set

namespace LiLiuRemoteRiesz

def differenceIntegrand (X : ℝ) (g : ℂ → ℂ) (s z : ℂ) : ℂ :=
  (X : ℂ)^z * (g (s+z)-g s) * (2/(z*(z+1)*(z+2)))

private def regular (X : ℝ) (g : ℂ → ℂ) (s z : ℂ) : ℂ :=
  (X : ℂ)^z * dslope (fun u => g (s+u)) 0 z * (2/((z+1)*(z+2)))

private theorem regular_eq {X : ℝ} {g : ℂ → ℂ} {s z : ℂ} (hz : z ≠ 0) :
    regular X g s z = differenceIntegrand X g s z := by
  simp only [regular, differenceIntegrand, dslope_of_ne _ hz, slope, vsub_eq_sub,
    sub_zero, add_zero, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem regular_differentiable {X : ℝ} (hX : 0 < X) {g : ℂ → ℂ} {s z : ℂ}
    (hg : AnalyticAt ℂ g (s+z)) (hz : -1 < z.re) :
    DifferentiableAt ℂ (regular X g s) z := by
  have h1 : z+1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have h2 : z+2 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have ha : AnalyticAt ℂ (fun u => g (s+u)) z :=
    hg.comp (analyticAt_const.add analyticAt_id)
  exact ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))).mul
    (ha.dslope 0).differentiableAt).mul ((differentiableAt_const (2 : ℂ)).div
      ((differentiableAt_id.add_const 1).mul (differentiableAt_id.add_const 2)) (mul_ne_zero h1 h2))

private theorem far_kernel (x v : ℝ) (hv : 1 ≤ |v|) :
    ‖2/(line x v * (line x v+1) * (line x v+2))‖ ≤ 16/(1+|v|)^3 := by
  let z := line x v
  have hz : |v| ≤ ‖z‖ := by simpa [z, line] using Complex.abs_im_le_norm z
  have h1 : |v| ≤ ‖z+1‖ := by simpa [z, line] using Complex.abs_im_le_norm (z+1)
  have h2 : |v| ≤ ‖z+2‖ := by simpa [z, line] using Complex.abs_im_le_norm (z+2)
  have hden : |v|^3 ≤ ‖z‖*‖z+1‖*‖z+2‖ := by
    rw [pow_succ, sq]
    gcongr
  have hv0 : 0 < |v| := by linarith
  have hp : (1+|v|)^3 ≤ (2*|v|)^3 := by gcongr; linarith
  change ‖(2 : ℂ)/(z*(z+1)*(z+2))‖ ≤ _
  rw [norm_div, norm_mul, norm_mul]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_div_iff₀ ((pow_pos hv0 3).trans_le hden) (by positivity)).mpr
  nlinarith

/-- Shift past the removable point of the subtracted logarithmic derivative.
The growth hypothesis is uniform over the closed strip and only needed above height one. -/
theorem difference_contour {X a b C : ℝ} (hX : 1 ≤ X) (ha : -1 < a)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≤ b) {g : ℂ → ℂ} {s : ℂ}
    (hg : ∀ z : ℂ, z.re ∈ Icc a b → AnalyticAt ℂ g (s+z)) (hC : 0 ≤ C)
    (hgrowth : ∀ x ∈ Icc a b, ∀ v : ℝ, 1 ≤ |v| →
      ‖g (s+line x v)-g s‖ ≤ C*(1+|v|)) :
    Integrable (fun v => differenceIntegrand X g s (line a v)) ∧
      verticalMellin a (differenceIntegrand X g s) = verticalMellin b (differenceIntegrand X g s) := by
  have hX0 := zero_lt_one.trans_le hX
  have hd (z : ℂ) (hz : z.re ∈ Icc a b) :=
    regular_differentiable hX0 (hg z hz) (ha.trans_le hz.1)
  have hf (x : ℝ) (hx : x ∈ Icc a b) (v : ℝ) (hv : 1 ≤ |v|) :
      ‖regular X g s (line x v)‖ ≤ (X^b*C*16)*(1+|v|)⁻¹^2 := by
    have hne : line x v ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      simp [line] at hh
      norm_num [hh] at hv
    rw [regular_eq hne, differenceIntegrand, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hX0, show (line x v).re = x by simp [line]]
    calc
      _ ≤ (X^b * (C*(1+|v|))) * (16/(1+|v|)^3) := by
        gcongr
        · exact hx.2
        · exact hgrowth x hx v hv
        · exact far_kernel x v hv
      _ = _ := by field_simp
  obtain ⟨D, _, hD⟩ := uniform_vertical_decay_of_far_bound _ a b hd _ (by positivity) hf
  have heq (x : ℝ) (hx : x ≠ 0) (v : ℝ) :
      regular X g s (line x v) = differenceIntegrand X g s (line x v) := by
    apply regular_eq
    intro he
    exact hx (by simpa [line] using congrArg Complex.re he)
  obtain ⟨hint, he⟩ := verticalMellin_shift_of_ae_eq _ _ a b D hab hd hD
    (Filter.Eventually.of_forall (heq a ha0))
  exact ⟨hint, he.trans (by simp only [verticalMellin, heq b hb0])⟩

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.difference_contour

import FuDilatedDiscrepancy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

noncomputable section
open MeasureTheory ConditionalGoldbach Set
open scoped Convolution
namespace LiLiuRemoteModel

private theorem twice_convolution {f g : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : ℝ) :
    deriv (deriv (f ⋆ g)) x = (deriv f ⋆ deriv g) x := by
  have hd : deriv (f ⋆ g) = deriv f ⋆ g := by
    funext y
    exact (hfc.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hf hg.continuous.locallyIntegrable y).deriv
  rw [hd]
  exact (hgc.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (hf.continuous_deriv (by simp)).locallyIntegrable hg x).deriv

private theorem conv_abs {f g : ℝ→ℝ} (x : ℝ) (hf : Integrable (fun u => f u^2))
    (hg : Integrable (fun u => g u^2)) (hm : (∫ u,g u^2)=∫ u,f u^2) :
    |(f ⋆ g) x| ≤ ∫ u,f u^2 := by
  let v (u : ℝ) := g (x-u)
  have hv : Integrable (fun u => v u^2) := hg.comp_sub_left x
  have he : (∫ u,v u^2)=∫ u,f u^2 := (integral_sub_left_eq_self (fun u => g u^2) volume x).trans hm
  have hi : Integrable (fun u => (f u^2+v u^2)/2) := (hf.add hv).div_const 2
  have hp (u : ℝ) : ‖f u*v u‖≤(f u^2+v u^2)/2 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith only [sq_nonneg (f u-v u),sq_nonneg (f u+v u)]
  have h := MeasureTheory.norm_integral_le_of_norm_le (f:=fun u => f u*v u) hi (Filter.Eventually.of_forall hp)
  rw [integral_div,integral_add hf hv,he,Real.norm_eq_abs] at h
  change |∫ u,f u*v u| ≤ _
  linarith only [h]

theorem signed_mass {f : ℝ→ℝ} (hf : FiniteModelWeight f) (x : ℝ) :
    |signedConvolution f x| ≤ 3*(∫ u : ℝ,f u^2) := by
  let g (u : ℝ) := f (-u)
  have hi : Integrable (fun u : ℝ => f u^2) := (hf.continuous.pow 2).integrable_of_hasCompactSupport
    (by simpa only [sq,Pi.mul_def] using hf.hasCompactSupport.mul_right (f':=f))
  have hg := conv_abs (f:=f) (g:=g) (-x) hi hi.comp_neg (integral_neg_eq_self (fun u => f u^2) volume)
  have hs := conv_abs x hi hi rfl
  rw [signedConvolution,FiniteModel.differenceConvolution_eq_convolution f hf,FiniteModel.sumConvolution_eq_convolution f hf]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hg,hs]

/-- The same Dirichlet energy controls the curvature at every real shift,
independently of the width of the nodes in the original test function. -/
theorem signed_curvature {f : ℝ→ℝ} (hf : FiniteModelWeight f) (x : ℝ) :
    |deriv (deriv (signedConvolution f)) x| ≤ 3*(∫ u : ℝ,deriv f u^2) := by
  let g (u : ℝ) := f (-u)
  have hs : ContDiff ℝ 1 f := hf.smooth.of_le (by norm_num)
  have hg : ContDiff ℝ 1 g := hs.comp contDiff_neg
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -hf.upper) (b := -hf.lower))
    intro u hu
    have hh := hf.mem_support_interval hu
    constructor <;> linarith [hh.1,hh.2]
  have hgd (u : ℝ) : deriv g u = -deriv f (-u) := by
    have hh := ((hs.differentiable (by simp) (-u)).hasDerivAt.comp u (hasDerivAt_neg u)).deriv
    simpa [g,Function.comp_def] using hh
  have hi : Integrable (fun u : ℝ => deriv f u^2) :=
    ((hs.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
      (by simpa only [sq,Pi.mul_def] using hf.hasCompactSupport.deriv.mul_right (f':=deriv f))
  have hi' : Integrable (fun u : ℝ => deriv g u^2) := by
    simp only [hgd,neg_sq]
    exact hi.comp_neg
  have mass : (∫ u : ℝ,deriv g u^2) = ∫ u : ℝ,deriv f u^2 := by
    simp only [hgd,neg_sq]
    exact integral_neg_eq_self (fun u : ℝ => deriv f u^2) volume
  have hdiff : differenceConvolution f=f ⋆ g := by
    funext y
    rw [←FiniteModel.differenceConvolution_even f hf y,FiniteModel.differenceConvolution_eq_convolution f hf,neg_neg]
  have hsum := FiniteModel.sumConvolution_eq_convolution f hf
  let D := differenceConvolution f
  let S := sumConvolution f
  have hD := FiniteModel.differenceConvolution_contDiff f hf
  have hS := FiniteModel.sumConvolution_contDiff f hf
  have hd₁ : deriv (signedConvolution f) = fun u => 2*deriv D u-deriv S u := by
    funext u
    exact (((hD.differentiable (by norm_num) u).hasDerivAt.const_mul 2).sub
      (hS.differentiable (by norm_num) u).hasDerivAt).deriv
  have hd₂ : deriv (deriv (signedConvolution f)) x=2*deriv (deriv D) x-deriv (deriv S) x := by
    rw [hd₁]
    have dD : ContDiff ℝ 1 (deriv D) := ContDiff.deriv' (hD.of_le (by norm_num))
    have dS : ContDiff ℝ 1 (deriv S) := ContDiff.deriv' (hS.of_le (by norm_num))
    exact (((dD.differentiable (by norm_num) x).hasDerivAt.const_mul 2).sub
      (dS.differentiable (by norm_num) x).hasDerivAt).deriv
  rw [hd₂]
  dsimp only [D,S]
  rw [hdiff,hsum,twice_convolution hs hg hf.hasCompactSupport hgc,twice_convolution hs hs hf.hasCompactSupport hf.hasCompactSupport]
  have ha := conv_abs x hi hi' mass
  have hb := conv_abs x hi hi rfl
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [ha,hb]

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.signed_curvature

import RemoteBaselineDerivative
import ConditionalGoldbach.Proofs.PoleModel
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Filter Set Complex ConditionalGoldbach LiLiuRemoteBaseline
open scoped Topology ComplexConjugate
namespace LiLiuRemotePole

/-- Product of the two archimedean factors along a symmetric frequency pair. -/
def gammaPair (γ : ℝ) (w : ℂ) :=
  gammaQuotient (w/2+line 0 γ)*gammaQuotient (w/2+conj (line 0 γ))

private lemma gammaPair_zero (γ : ℝ) : gammaPair γ 0 = 1 := by
  simpa [gammaPair] using gammaQuotient_imaginary_product γ

private lemma gammaPair_regular (γ : ℝ) : DifferentiableAt ℂ (gammaPair γ) 0 := by
  have hg {z : ℂ} (hz : z.re = 0) :
      DifferentiableAt ℂ (fun w : ℂ => gammaQuotient (w/2+z)) 0 := by
    have ho : DifferentiableAt ℂ gammaQuotient ((0:ℂ)/2+z) := by
      simpa using gammaQuotient_differentiableAt_zero_real hz
    exact ho.comp (f := fun w : ℂ => w/2+z) 0 (by fun_prop)
  exact (hg (z := line 0 γ) (by simp [line])).mul
    (hg (z := conj (line 0 γ)) (by simp [line]))

private def zetaPair (w : ℂ) := riemannZeta₁ (1+w)*riemannZeta₁ (1-w)

private lemma zetaPair_stationary : HasDerivAt zetaPair 0 0 := by
  let v := deriv riemannZeta₁ 1
  have h₁ : HasDerivAt riemannZeta₁ v (1+(0:ℂ)) := by
    rw [add_zero]; exact (differentiable_riemannZeta₁ 1).hasDerivAt
  have h₂ : HasDerivAt riemannZeta₁ v (1-(0:ℂ)) := by
    rw [sub_zero]; exact (differentiable_riemannZeta₁ 1).hasDerivAt
  have hp := h₁.comp (h := fun w : ℂ => 1+w) 0 ((hasDerivAt_id' (0:ℂ)).const_add 1)
  have hm := h₂.comp (h := fun w : ℂ => 1-w) 0 ((hasDerivAt_id' (0:ℂ)).const_sub 1)
  unfold zetaPair
  simpa [Pi.mul_def,Function.comp_def,riemannZeta₁_one] using hp.mul hm

def poleCoefficient (N : ℕ) (γ : ℝ) : ℂ :=
  -(conductorCorrection N + Complex.log ((Real.pi:ℂ)/N) + deriv (gammaPair γ) 0)

private def regularModel (N : ℕ) (γ : ℝ) (w : ℂ) :=
  -(((singularSeries N:ℂ)*baselineProductR N w)*((Real.pi:ℂ)/N)^w*zetaPair w*gammaPair γ w)

private lemma regularModel_zero (N : ℕ) (he : Even N) (hn : 0 < N) (γ : ℝ) :
    regularModel N γ 0 = -1 := by
  simp [regularModel,baselineProductR_zero N he hn,zetaPair,riemannZeta₁_one,gammaPair_zero]

private lemma regularModel_derivative (N : ℕ) (he : Even N) (hn : 0 < N) (γ : ℝ) :
    HasDerivAt (regularModel N γ) (poleCoefficient N γ) 0 := by
  have hnz : (Real.pi:ℂ)/(N:ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by exact_mod_cast hn.ne')
  have hc := (hasDerivAt_id' (0:ℂ)).const_cpow (c := (Real.pi:ℂ)/N) (Or.inl hnz)
  have hd := ((((normalized_baseline_derivative N he hn).mul hc).mul zetaPair_stationary).mul
    (gammaPair_regular γ).hasDerivAt).neg
  unfold regularModel
  simpa [Pi.mul_def,Pi.neg_def,poleCoefficient,zetaPair,riemannZeta₁_one,gammaPair_zero,
    baselineProductR_zero N he hn] using hd

private lemma regularModel_eq (N : ℕ) (he : Even N) (hn : 0 < N) (γ : ℝ)
    {w : ℂ} (hw : 0 < w.re) :
    regularModel N γ w =
      w^2*continuedModel N (w/2+line 0 γ) (w/2+conj (line 0 γ)) := by
  have hw0 : w ≠ 0 := fun e => by simp [e] at hw
  have hc : conj (line 0 γ) = -line 0 γ := by simp [line]
  have hs : w/2+line 0 γ+(w/2+conj (line 0 γ)) = w := by rw [hc]; ring
  have ht : 1-(w/2+line 0 γ)-(w/2+conj (line 0 γ)) = 1-w := by rw [sub_sub,hs]
  unfold continuedModel regularModel zetaPair gammaPair
  rw [hs,ht,densityEulerProduct_eq_zeta_baseline N he hn hw,
    riemannZeta_eq_inv_sub_mul (show 1+w ≠ 1 by simpa using hw0),
    riemannZeta_eq_inv_sub_mul (show 1-w ≠ 1 by simpa using hw0)]
  simp only [add_sub_cancel_left,sub_sub_cancel_left]
  field_simp

/-- The first surviving pole of the frozen continued model after its double
pole is removed. The frequency and the modulus are held fixed in this limit. -/
theorem continuedModel_first_pole (N : ℕ) (he : Even N) (hn : 0 < N) (γ : ℝ) :
    Tendsto (fun w : ℝ => (w:ℂ) * (continuedModel N ((w:ℂ)/2+line 0 γ)
      ((w:ℂ)/2+conj (line 0 γ)) + 1/(w:ℂ)^2)) (𝓝[>] 0) (𝓝 (poleCoefficient N γ)) := by
  have hc : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < x from hx))
  apply ((regularModel_derivative N he hn γ).tendsto_slope.comp hc).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hpos : 0 < w := hw
  have hnz : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  simp only [Function.comp_apply,slope_def_field,sub_zero,regularModel_zero N he hn,
    regularModel_eq N he hn γ (w := (w:ℂ)) hpos]
  field_simp
  ring

end LiLiuRemotePole

#print axioms LiLiuRemotePole.continuedModel_first_pole

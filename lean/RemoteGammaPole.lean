import RemoteModelPole
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section

open Complex ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemotePole

private theorem deriv_shifted_quotient (z : ℂ) (hz : z.re = 0) :
    HasDerivAt (fun w : ℂ => gammaQuotient (w/2+z))
      (-(logDeriv Gamma ((3/2-z)/2) + logDeriv Gamma ((3/2+z)/2))/4 * gammaQuotient z) 0 := by
  let a := (3/2-z)/2
  let b := (3/2+z)/2
  have ha : 0 < a.re := by norm_num [a,hz]
  have hb : 0 < b.re := by norm_num [b,hz]
  have hf := ((hasDerivAt_id' (0:ℂ)).div_const 2).add_const z
  have hm := ((hf.const_sub (3/2)).div_const 2)
  have hp := ((hf.const_add (3/2)).div_const 2)
  have hga := (hasDerivAt_Gamma_of_re_pos ha).differentiableAt.hasDerivAt.comp_of_eq 0 hm
    (by simp [a])
  have hgb := (hasDerivAt_Gamma_of_re_pos hb).differentiableAt.hasDerivAt.comp_of_eq 0 hp
    (by simp [b])
  have hane := Gamma_ne_zero_of_re_pos ha
  have hbne := Gamma_ne_zero_of_re_pos hb
  have hd := hga.div hgb (by simpa [b,Function.comp_def] using hbne)
  apply hd.congr_deriv
  change (deriv Gamma a * (-(1/2)/2) * Gamma ((3/2+(0/2+z))/2) -
    Gamma ((3/2-(0/2+z))/2) * (deriv Gamma b * ((1/2)/2))) /
    Gamma ((3/2+(0/2+z))/2)^2 =
      -(logDeriv Gamma a + logDeriv Gamma b)/4*(Gamma a/Gamma b)
  simp only [zero_div,zero_add,logDeriv_apply]
  change (deriv Gamma a * (-(1/2)/2) * Gamma b -
    Gamma a * (deriv Gamma b * ((1/2)/2))) / Gamma b^2 = _
  field_simp [hane,hbne]
  ring

/-- The logarithmic derivatives at the two conjugate Gamma arguments contribute equally. -/
theorem gammaPair_deriv_zero (γ : ℝ) :
    deriv (gammaPair γ) 0 =
      -(logDeriv Gamma ((3/2+line 0 γ)/2) + logDeriv Gamma ((3/2-line 0 γ)/2))/2 := by
  let z := line 0 γ
  have hz : z.re = 0 := by simp [z,line]
  have hc : conj z = -z := by simp [z,line]
  have hg := (deriv_shifted_quotient z hz).mul (deriv_shifted_quotient (conj z) (by simpa using hz))
  have hq : gammaQuotient z * gammaQuotient (-z) = 1 := by
    rw [← hc]
    exact gammaQuotient_imaginary_product γ
  apply hg.deriv.trans
  simp only [hc, zero_div, zero_add, sub_neg_eq_add, ← sub_eq_add_neg, zero_sub]
  change _ = -(logDeriv Gamma ((3/2+z)/2) + logDeriv Gamma ((3/2-z)/2))/2
  linear_combination -(logDeriv Gamma ((3/2+z)/2) + logDeriv Gamma ((3/2-z)/2))/2 * hq

private lemma gamma_logDeriv_conj (z : ℂ) : logDeriv Gamma (conj z) = conj (logDeriv Gamma z) := by
  have he : (conj ∘ Gamma ∘ conj : ℂ → ℂ) = Gamma := by
    ext1 t
    simp [Function.comp_def, Gamma_conj]
  have hd := congrFun (deriv_conj_conj (f := Gamma)) (conj z)
  rw [he] at hd
  simpa [logDeriv_apply, Gamma_conj] using congrArg (fun v => v / conj (Gamma z)) hd

theorem gammaPair_deriv_zero_real (γ : ℝ) :
    deriv (gammaPair γ) 0 = -((logDeriv Gamma ((3/2+line 0 γ)/2)).re : ℂ) := by
  rw [gammaPair_deriv_zero]
  have hc : (3/2-line 0 γ)/2 = conj ((3/2+line 0 γ)/2) := by
    simp [line,sub_eq_add_neg,map_ofNat]
  rw [hc,gamma_logDeriv_conj,Complex.add_conj]
  push_cast
  ring

end LiLiuRemotePole

#print axioms LiLiuRemotePole.gammaPair_deriv_zero
#print axioms LiLiuRemotePole.gammaPair_deriv_zero_real

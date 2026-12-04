import RemoteStripPower
import ConditionalGoldbach.Proofs.PoleModel

namespace LiLiuRemotePole

open Filter Complex ConditionalGoldbach
open scoped Topology ComplexConjugate

/-- The two regularized zeta factors and the two gamma quotients converge to one
at conjugate boundary points, with independent complex displacements. -/
theorem strip_arch_tendsto (γ : ℝ) (a b : ℂ) :
    Tendsto (fun N : ℕ =>
      let w := stripWidth N (a+b)
      let s := line 0 γ + stripWidth N a
      let z := conj (line 0 γ) + stripWidth N b
      riemannZeta₁ (1+w) * riemannZeta₁ (1-w) * gammaQuotient s * gammaQuotient z)
      atTop (𝓝 1) := by
  have hplus (x u : ℂ) : Tendsto (fun N : ℕ => x + stripWidth N u) atTop (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add (stripWidth_tendsto u)
  have hminus : Tendsto (fun N : ℕ => 1 - stripWidth N (a+b)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℂ))).sub (stripWidth_tendsto (a+b))
  have hz := differentiable_riemannZeta₁.continuous.continuousAt (x := (1 : ℂ))
  have hγ (s : ℂ) (hs : s.re = 0) :=
    (gammaQuotient_differentiableAt_zero_real hs).continuousAt
  have hg := (hγ (line 0 γ) (by simp [line])).tendsto.comp (hplus (line 0 γ) a)
  have hgc := (hγ (conj (line 0 γ)) (by simp [line])).tendsto.comp (hplus (conj (line 0 γ)) b)
  simpa only [Function.comp_def, riemannZeta₁_one, one_mul, gammaQuotient_imaginary_product] using
    ((((hz.tendsto.comp (hplus 1 (a+b))).mul (hz.tendsto.comp hminus)).mul hg).mul hgc)

end LiLiuRemotePole

#print axioms LiLiuRemotePole.strip_arch_tendsto

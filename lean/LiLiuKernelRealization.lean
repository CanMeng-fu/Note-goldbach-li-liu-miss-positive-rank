import LiLiuKernelSeries
import LiLiuStripNonvanishing
import LiLiuHardyEvaluation

namespace LiLiuPositiveRank

open MeasureTheory

noncomputable def kernelDiagonal (N : ℕ) (w : ℂ) (n : ℕ) : ℂ :=
  if 0 < n ∧ Nat.Coprime n N then (↑(ArithmeticFunction.vonMangoldt n) : ℂ)^2 /
    (n : ℂ)^(1+w) else 0

noncomputable def kernelEuler (N : ℕ) (w : ℂ) (p : ℕ) : ℂ :=
  if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ)^(-w) / ((p : ℂ)-2) else 1

noncomputable def kernelGammaRatio (s : ℂ) : ℂ :=
  Complex.Gamma ((3/2-s)/2) / Complex.Gamma ((3/2+s)/2)

noncomputable def frozenHardyKernel (N : ℕ) [NeZero N] (s z : ℂ) : ℂ :=
  let w := s + star z
  let L := fun (χ : DirichletCharacter ℂ N) (t : ℂ) =>
    deriv χ.LFunction (1/2+t) / χ.LFunction (1/2+t)
  let P := (2 / (N.totient : ℂ)) *
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
       L χ s * star (L χ z)
  let M := (singularSeries N : ℂ) * ((Real.pi : ℂ)/N)^w *
    (∏' p : ℕ, kernelEuler N w p) * riemannZeta (1-w) * kernelGammaRatio s *
    kernelGammaRatio (star z)
  (P - (∑' n : ℕ, kernelDiagonal N w n) - M) / ((1+s)*(1+star z))

abbrev StripPoint (N : ℕ) (s : ℂ) := s.re ∈ Set.Ioo (1/Real.log N) (1/8 : ℝ)

def frozenRealizes (N : ℕ) [NeZero N]
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N)) : Prop :=
  ∀ s z : ℂ, StripPoint N s → StripPoint N z →
    Summable (fun n => ‖kernelDiagonal N (s + star z) n‖) ∧
    Multipliable (kernelEuler N (s + star z)) ∧
    (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
      χ.LFunction (1/2+s) ≠ 0 ∧ χ.LFunction (1/2+z) ≠ 0) ∧
    (∀ v : Lp ℂ 2 (hardyMeasure N),
      Integrable (fun τ : ℝ => v τ * Complex.exp (s*τ)) ∧
      Integrable (fun τ : ℝ => v τ * Complex.exp (z*τ))) ∧
    ∃ v : Lp ℂ 2 (hardyMeasure N), (∀ h, hardyEval N h z = inner ℂ v h) ∧
      hardyEval N (T v) s = frozenHardyKernel N s z

/-- With local GRH, all analytic side conditions of the frozen realization
follow. The only remaining identity specifies the action on evaluation vectors. -/
theorem frozenRealizes_iff_kernel_action {N : ℕ} [NeZero N] (hN : 1 < N)
    (hG : frozenLocalGRH N)
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N)) :
    frozenRealizes N T ↔ ∀ (s z : ℂ) (_ : StripPoint N s) (hz : StripPoint N z),
      hardyEval N (T (hardyEvalVector hz)) s = frozenHardyKernel N s z := by
  constructor
  · intro h s z hs hz
    obtain ⟨_, _, _, _, v, hv, hpair⟩ := h s z hs hz
    have heq : v = hardyEvalVector hz := by
      apply ext_inner_right ℂ
      intro u
      exact (hv u).symm.trans (hardyEval_eq_inner hz u)
    simpa [heq] using hpair
  · intro h s z hs hz
    have hlog := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
    have hs0 := (one_div_pos.mpr hlog).trans hs.1
    have hz0 := (one_div_pos.mpr hlog).trans hz.1
    have hw : 0 < (s + star z).re := by simpa using add_pos hs0 hz0
    exact ⟨LiLiuKernelSeries.summable_norm_diagonal N hw,
      LiLiuKernelSeries.multipliable_euler N hw, fun χ _ =>
        ⟨frozen_strip_nonvanishing hG χ hs0 hs.2, frozen_strip_nonvanishing hG χ hz0 hz.2⟩,
      fun v => ⟨hardyEval_integrable hs v, hardyEval_integrable hz v⟩,
      hardyEvalVector hz, hardyEval_eq_inner hz, h s z hs hz⟩

end LiLiuPositiveRank

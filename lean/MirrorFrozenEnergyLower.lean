import MirrorProfileEnergy

noncomputable section
open MeasureTheory

namespace LiLiuPositiveRank

/-- For the frozen profile the derivative energy is at least sixteen times its mass. -/
theorem mirror_profile_energy_lower :
    16 * (∫ u : ℝ, mirrorProfile u^2) ≤ ∫ u : ℝ, deriv mirrorProfile u^2 := by
  let F := fun u : ℝ => (u-1/2)*mirrorProfile u^2
  have smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_id.sub contDiff_const).mul (mirror_smooth.pow 2)
  have compact : HasCompactSupport F := by
    apply HasCompactSupport.intro (K := Set.Icc (0:ℝ) 1) isCompact_Icc
    intro u hu
    have out : ¬(0 < u ∧ u < 1) := fun h => hu ⟨h.1.le,h.2.le⟩
    simp [F,mirrorProfile,out]
  have iF : Integrable (deriv F) :=
    (smooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport compact.deriv
  have hFzero : (∫ u : ℝ, deriv F u) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun u => (smooth.differentiable (by simp) u).hasDerivAt) iF
      (smooth.continuous.integrable_of_hasCompactSupport compact)
  have mass : Integrable (fun u : ℝ => mirrorProfile u^2) :=
    (mirror_smooth.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using mirror_compact.mul_right (f' := mirrorProfile))
  have energy : Integrable (fun u : ℝ => deriv mirrorProfile u^2) :=
    ((mirror_smooth.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using mirror_compact.deriv.mul_right (f' := deriv mirrorProfile))
  have bound (u : ℝ) : 16*(mirrorProfile u^2 - deriv F u) ≤ deriv mirrorProfile u^2 := by
    let z := (u*(1-u))⁻¹
    have hρ : HasDerivAt mirrorProfile (z^2*mirrorProfile u*(1-2*u)) u := mirror_profile_hasDerivAt u
    have hu' : HasDerivAt (fun t : ℝ => t-1/2) 1 u := (hasDerivAt_id' u).sub_const _
    rw [show deriv F u = _ from (hu'.mul (hρ.pow 2)).deriv, hρ.deriv]
    by_cases hu : 0 < u ∧ u < 1
    · have hb := mul_pos hu.1 (sub_pos.mpr hu.2)
      have hz : 4 ≤ z := by
        change 4 ≤ (u*(1-u))⁻¹
        rw [← one_div, le_div_iff₀ hb]
        nlinarith only [sq_nonneg (2*u-1)]
      have hzsq : 0 ≤ z^2-16 := by nlinarith only [hz, sq_nonneg (z-4)]
      have h := mul_nonneg (sq_nonneg ((1-2*u)*z*mirrorProfile u)) hzsq
      dsimp
      nlinarith only [h]
    · simp [mirrorProfile, hu]
  have h := integral_mono ((mass.sub iF).const_mul 16) energy bound
  simpa only [Pi.sub_apply, integral_const_mul, integral_sub mass iF, hFzero, sub_zero] using h

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.mirror_profile_energy_lower

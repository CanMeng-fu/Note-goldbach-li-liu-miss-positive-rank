import MirrorProfileEnergy

noncomputable section
open MeasureTheory

namespace LiLiuPositiveRank

/-- Positivity certificate for the polynomial obtained from the cubic multiplier. -/
theorem mirror_cubic_quartic_pos {v : ℝ} (hv : 0 ≤ v) :
    0 < 64-229*v^2+144*v^3+27*v^4 := by
  have h := mul_nonneg (sq_nonneg (v-7/8))
    (show 0 ≤ 27*v^2+(54*(7/8)+144)*v+1/64 by positivity)
  nlinarith only [h, sq_nonneg (v-7/8+301/(128*170))]

private theorem cubic_pointwise {y v a t : ℝ} (hv : 0 < v) (hy : v = 1-4*y^2)
    (ht : t*v^2 = -32*y*a) :
    (85/4)*a^2 ≤ t^2 + ((85/4+432*y^2)*a^2+(85/4*y+144*y^3)*(2*a*t)) := by
  have h :
      v^4*(t^2+((85/4+432*y^2)*a^2+(85/4*y+144*y^3)*(2*a*t))-(85/4)*a^2) =
        16*y^2*a^2*(64-229*v^2+144*v^3+27*v^4) := by
    calc
      _ = (t*v^2)^2+432*y^2*a^2*v^4+2*(85/4*y+144*y^3)*a*v^2*(t*v^2) := by ring
      _ = _ := by rw [ht,hy]; ring
  have hn : 0 ≤ 16*y^2*a^2*(64-229*v^2+144*v^3+27*v^4) :=
    mul_nonneg (by positivity) (mirror_cubic_quartic_pos hv.le).le
  rw [← h] at hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (pow_pos hv 4))

/-- The cubic multiplier gives an 85/4 lower bound for the energy-to-mass ratio. -/
theorem mirror_profile_cubic_energy_lower :
    (85/4)*(∫ u : ℝ, mirrorProfile u^2) ≤ ∫ u : ℝ, deriv mirrorProfile u^2 := by
  let y := fun u : ℝ => u-1/2
  let g := fun u : ℝ => 85/4*y u + 144*(y u)^3
  let F := fun u : ℝ => g u*mirrorProfile u^2
  have smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    (show ContDiff ℝ (⊤ : ℕ∞) g by dsimp [g,y]; fun_prop).mul (mirror_smooth.pow 2)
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
  have bound (u : ℝ) : (85/4)*mirrorProfile u^2 ≤ deriv mirrorProfile u^2+deriv F u := by
    have hy : HasDerivAt y 1 u := (hasDerivAt_id' u).sub_const _
    have hg : HasDerivAt g (85/4+432*(y u)^2) u := by
      convert (hy.const_mul (85/4)).add ((hy.pow 3).const_mul 144) using 1
      norm_num
      ring
    have hρ := mirror_profile_hasDerivAt u
    have hF : deriv F u = (85/4+432*(y u)^2)*mirrorProfile u^2+
        g u*(2*mirrorProfile u*deriv mirrorProfile u) := by
      simpa only [F, Pi.pow_apply, Pi.mul_def, Pi.pow_def, Nat.reduceSub, pow_one, Nat.cast_ofNat] using
        (hg.mul ((mirror_smooth.differentiable (by simp) u).hasDerivAt.pow 2)).deriv
    rw [hF]
    by_cases hu : 0 < u ∧ u < 1
    · let b := u*(1-u)
      have hb : 0 < b := mul_pos hu.1 (sub_pos.mpr hu.2)
      apply cubic_pointwise (v:=4*b) (by positivity) (by dsimp [b,y]; ring)
      rw [hρ.deriv]
      change b⁻¹^2 * mirrorProfile u*(1-2*u)*(4*b)^2 = -32*(y u)*mirrorProfile u
      dsimp [y]
      field_simp
      ring
    · simp [hρ.deriv,mirrorProfile,hu]
  have h := integral_mono (mass.const_mul (85/4)) (energy.add iF) bound
  simpa only [Pi.add_apply, integral_const_mul, integral_add energy iF, hFzero, add_zero] using h

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.mirror_cubic_quartic_pos
#print axioms LiLiuPositiveRank.mirror_profile_cubic_energy_lower

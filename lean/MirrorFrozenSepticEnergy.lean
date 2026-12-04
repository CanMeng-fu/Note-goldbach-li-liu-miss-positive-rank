import MirrorProfileEnergy

noncomputable section
open MeasureTheory

namespace LiLiuPositiveRank

private def septicPolynomial (x : ℝ) := 5-138*x+1586*x^2-7640*x^3+15317*x^4-10326*x^5+1708*x^6

private theorem septic_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ septicPolynomial x := by
  by_cases ht0 : 8*x ≤ 1
  · have ha : 0 ≤ 8*x-0 := by linarith
    have hb : 0 ≤ 1-8*x := by linarith
    have hpos : 0 ≤ 327680*(1-8*x)^6+
        835584*(8*x-0)^1*(1-8*x)^5+
        886784*(8*x-0)^2*(1-8*x)^4+
        766976*(8*x-0)^3*(1-8*x)^3+
        665936*(8*x-0)^4*(1-8*x)^2+
        345588*(8*x-0)^5*(1-8*x)^1+
        68175*(8*x-0)^6 := by positivity
    unfold septicPolynomial
    nlinarith only [hpos]
  by_cases ht1 : 8*x ≤ 2
  · have ha : 0 ≤ 8*x-1 := by linarith
    have hb : 0 ≤ 2-8*x := by linarith
    have hpos : 0 ≤ 68175*(2-8*x)^6+
        472512*(8*x-1)^1*(2-8*x)^5+
        1300556*(8*x-1)^2*(2-8*x)^4+
        1644992*(8*x-1)^3*(2-8*x)^3+
        982352*(8*x-1)^4*(2-8*x)^2+
        260352*(8*x-1)^5*(2-8*x)^1+
        27200*(8*x-1)^6 := by positivity
    unfold septicPolynomial
    nlinarith only [hpos]
  by_cases ht2 : 8*x ≤ 3
  · have ha : 0 ≤ 8*x-2 := by linarith
    have hb : 0 ≤ 3-8*x := by linarith
    have hpos : 0 ≤ 27200*(3-8*x)^6+
        66048*(8*x-2)^1*(3-8*x)^5+
        10832*(8*x-2)^2*(3-8*x)^4+
        151744*(8*x-2)^3*(3-8*x)^3+
        706892*(8*x-2)^4*(3-8*x)^2+
        819312*(8*x-2)^5*(3-8*x)^1+
        292607*(8*x-2)^6 := by positivity
    unfold septicPolynomial
    nlinarith only [hpos]
  by_cases ht3 : 8*x ≤ 4
  · have ha : 0 ≤ 8*x-3 := by linarith
    have hb : 0 ≤ 4-8*x := by linarith
    have hpos : 0 ≤ 292607*(4-8*x)^6+
        2691972*(8*x-3)^1*(4-8*x)^5+
        10070192*(8*x-3)^2*(4-8*x)^4+
        19548032*(8*x-3)^3*(4-8*x)^3+
        20746496*(8*x-3)^4*(4-8*x)^2+
        11412480*(8*x-3)^5*(4-8*x)^1+
        2543616*(8*x-3)^6 := by positivity
    unfold septicPolynomial
    nlinarith only [hpos]

  · have ha : 0 ≤ 8*x-4 := by linarith
    have hb : 0 ≤ 8-8*x := by linarith
    have hpos : 0 ≤ 621*(8-8*x)^6+
        7485*(8*x-4)^1*(8-8*x)^5+
        35291*(8*x-4)^2*(8-8*x)^4+
        81632*(8*x-4)^3*(8-8*x)^3+
        94592*(8*x-4)^4*(8-8*x)^2+
        49152*(8*x-4)^5*(8-8*x)^1+
        8192*(8*x-4)^6 := by positivity
    unfold septicPolynomial
    nlinarith only [hpos]

private theorem septic_pointwise {y v a t : ℝ} (hv : 0 < v) (hy : v = 1-4*y^2)
    (ht : t*v^2 = -32*y*a) :
    (45/2)*a^2 ≤ t^2 + ((45/2+426*y^2+3280*y^4+54656*y^6)*a^2+
      (45/2*y+142*y^3+656*y^5+7808*y^7)*(2*a*t)) := by
  let g := 45/2*y+142*y^3+656*y^5+7808*y^7
  let dg := 426*y^2+3280*y^4+54656*y^6
  have he : v^4*(t^2+((45/2+dg)*a^2+g*(2*a*t))-(45/2)*a^2) =
      2*y^2*a^2*septicPolynomial (4*y^2) := by
    calc
      _ = (t*v^2)^2 + dg*a^2*v^4+2*g*a*v^2*(t*v^2) := by ring
      _ = _ := by rw [ht,hy]; dsimp [g,dg,septicPolynomial]; ring
  have hpoly := septic_nonneg (by positivity : 0≤4*y^2) (by linarith only [hy,hv])
  have hp : 0 ≤ 2*y^2*a^2*septicPolynomial (4*y^2) := mul_nonneg (by positivity) hpoly
  rw [←he] at hp
  have hh := sub_nonneg.mp (nonneg_of_mul_nonneg_right hp (pow_pos hv 4))
  simpa only [dg,g,add_assoc] using hh

/-- The seventh-degree multiplier gives a 45/2 lower bound for the energy-to-mass ratio. -/
theorem mirror_profile_septic_energy_lower :
    (45/2)*(∫ u : ℝ, mirrorProfile u^2) ≤ ∫ u : ℝ, deriv mirrorProfile u^2 := by
  let y := fun u : ℝ => u-1/2
  let g := fun u : ℝ => 45/2*y u + 142*(y u)^3+656*(y u)^5+7808*(y u)^7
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
  have bound (u : ℝ) : (45/2)*mirrorProfile u^2 ≤ deriv mirrorProfile u^2+deriv F u := by
    have hy : HasDerivAt y 1 u := (hasDerivAt_id' u).sub_const _
    have hg : HasDerivAt g (45/2+426*(y u)^2+3280*(y u)^4+54656*(y u)^6) u := by
      convert (((hy.const_mul (45/2)).add ((hy.pow 3).const_mul 142)).add ((hy.pow 5).const_mul 656)).add ((hy.pow 7).const_mul 7808) using 1
      norm_num
      ring
    have hρ := mirror_profile_hasDerivAt u
    have hF : deriv F u = (45/2+426*(y u)^2+3280*(y u)^4+54656*(y u)^6)*mirrorProfile u^2+
        g u*(2*mirrorProfile u*deriv mirrorProfile u) := by
      simpa only [F, Pi.pow_apply, Pi.mul_def, Pi.pow_def, Nat.reduceSub, pow_one, Nat.cast_ofNat] using
        (hg.mul ((mirror_smooth.differentiable (by simp) u).hasDerivAt.pow 2)).deriv
    rw [hF]
    by_cases hu : 0 < u ∧ u < 1
    · let b := u*(1-u)
      have hb : 0 < b := mul_pos hu.1 (sub_pos.mpr hu.2)
      apply septic_pointwise (v:=4*b) (by positivity) (by dsimp [b,y]; ring)
      rw [hρ.deriv]
      change b⁻¹^2 * mirrorProfile u*(1-2*u)*(4*b)^2 = -32*(y u)*mirrorProfile u
      dsimp [y]
      field_simp
      ring
    · simp [hρ.deriv,mirrorProfile,hu]
  have h := integral_mono (mass.const_mul (45/2)) (energy.add iF) bound
  simpa only [Pi.add_apply, integral_const_mul, integral_add energy iF, hFzero, add_zero] using h

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.mirror_profile_septic_energy_lower

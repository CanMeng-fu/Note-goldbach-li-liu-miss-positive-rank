import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Support

open Set MeasureTheory
open scoped ContDiff

namespace LiLiuFlatMirror

private def p (u : ℝ) : ℝ := u * (1-u)

noncomputable def profile (u : ℝ) : ℝ := (u*(1-u)) * expNegInvGlue (1000*(u*(1-u)))

theorem profile_smooth : ContDiff ℝ (⊤ : ℕ∞) profile := by unfold profile; fun_prop

private lemma p_pos {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < p u :=
  mul_pos hu.1 (sub_pos.mpr hu.2)

theorem profile_zero_of_notMem {u : ℝ} (hu : u ∉ Ioo 0 1) : profile u = 0 := by
  have hp : u*(1-u) ≤ 0 := by
    by_cases h : 0 < u
    · exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (le_of_not_gt fun h' => hu ⟨h,h'⟩))
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (by linarith)
  simp [profile, expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 1000) hp)]

theorem profile_nonneg (u : ℝ) : 0 ≤ profile u := by
  by_cases hu : u ∈ Ioo 0 1
  · exact mul_nonneg (p_pos hu).le (expNegInvGlue.nonneg _)
  · rw [profile_zero_of_notMem hu]

private lemma profile_inside {u : ℝ} (hu : u ∈ Ioo 0 1) :
    profile u = p u * Real.exp (-(1000*p u)⁻¹) := by
  change p u * expNegInvGlue (1000*p u) = _
  have hp := p_pos hu
  simp [expNegInvGlue, not_le.mpr (show 0 < 1000*p u by positivity)]

theorem abs_profile_le_quarter (u : ℝ) : |profile u| ≤ 1/4 := by
  rw [abs_of_nonneg (profile_nonneg u)]
  by_cases hu : u ∈ Ioo 0 1
  · rw [profile_inside hu]
    have hp := p_pos hu
    have he : Real.exp (-(1000*p u)⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (inv_nonneg.mpr (by positivity)))
    calc
      _ ≤ p u * 1 := mul_le_mul_of_nonneg_left he hp.le
      _ ≤ _ := by dsimp [p]; nlinarith [sq_nonneg (u-1/2)]
  · simp [profile_zero_of_notMem hu]

theorem abs_profile_le_one (u : ℝ) : |profile u| ≤ 1 :=
  (abs_profile_le_quarter u).trans (by norm_num)

private lemma int_to_interval (g : ℝ → ℝ) (hg : ∀ x ∉ Ioo 0 1, g x = 0) :
    (∫ u, g u) = ∫ u in (0:ℝ)..1, g u := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (0:ℝ) 1) (f := g)
    (fun u hu => hg u (fun h => hu ⟨h.1,h.2.le⟩))).symm

private lemma p_deriv (u : ℝ) : HasDerivAt p (1-2*u) u := by
  unfold p
  convert (hasDerivAt_id u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)) using 1 <;>
    first | rfl | (dsimp; ring)

private lemma profile_deriv (u : ℝ) :
    deriv profile u = (1-2*u) * expNegInvGlue (1000*p u) +
    p u * (((1000*p u)⁻¹)^2 * expNegInvGlue (1000*p u) * (1000*(1-2*u))) := by
  have hg (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹^2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hg' := (hg _).comp u ((p_deriv u).const_mul (1000 : ℝ))
  exact ((p_deriv u).mul hg').deriv

private lemma profile_deriv_zero {u : ℝ} (hu : u ∉ Ioo 0 1) : deriv profile u = 0 := by
  have h : ¬0 < p u := by
    intro hp
    obtain ⟨hu', h'⟩ | ⟨hu', h'⟩ := mul_pos_iff.mp hp
    · exact hu ⟨hu', by linarith⟩
    · linarith
  rw [profile_deriv, expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : (0:ℝ) ≤ 1000) (le_of_not_gt h))]
  ring

private lemma profile_deriv_sq_le {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (deriv profile u)^2 ≤ (1-2*u)^2 := by
  let a := (1000*p u)⁻¹
  have hp := p_pos hu
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : (1+a)*Real.exp (-a) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp a]
  have hge : 0 ≤ (1+a)*Real.exp (-a) := by positivity
  have hder : deriv profile u = (1-2*u) * ((1+a)*Real.exp (-a)) := by
    rw [profile_deriv]
    simp only [expNegInvGlue, ite_eq_right (not_le.mpr (show 0 < 1000*p u by positivity)), a]
    field_simp
  rw [hder, mul_pow]
  calc
    _ ≤ (1-2*u)^2 * (1:ℝ)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hge he 2) (sq_nonneg _)
    _ = _ := by ring

private lemma mass_pointwise {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (p u)^2 - p u/500 ≤ (profile u)^2 := by
  have hp := p_pos hu
  rw [profile_inside hu, mul_pow, ← Real.exp_nat_mul]
  have he := Real.add_one_le_exp ((2:ℝ) * -(1000*p u)⁻¹)
  calc
    _ = (p u)^2 * (2 * -(1000*p u)⁻¹ + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg _)

private lemma poly_mass : (∫ u in (0:ℝ)..1, (p u)^2 - p u/500) = 33/1000 := by
  let A := fun u : ℝ => u^5/5 - u^4/2 + u^3/3 + u^3/1500 - u^2/1000
  have hd (u : ℝ) : HasDerivAt A ((p u)^2 - p u/500) u := by
    unfold A
    convert (((((hasDerivAt_pow 5 u).div_const 5).sub ((hasDerivAt_pow 4 u).div_const 2)).add
      ((hasDerivAt_pow 3 u).div_const 3)).add ((hasDerivAt_pow 3 u).div_const 1500)).sub
      ((hasDerivAt_pow 2 u).div_const 1000) using 1
    dsimp [p]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; unfold p; fun_prop)]
  norm_num [A]

theorem profile_mass_lower : (33/1000 : ℝ) ≤ ∫ u : ℝ, (profile u)^2 := by
  rw [int_to_interval _ (fun u hu => by simp [profile_zero_of_notMem hu]), ← poly_mass]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (by apply Continuous.intervalIntegrable; unfold p; fun_prop)
    ((profile_smooth.continuous.pow 2).intervalIntegrable ..) (fun _ hu => mass_pointwise hu)

private lemma poly_energy : (∫ u in (0:ℝ)..1, (1-2*u)^2) = 1/3 := by
  let A := fun u : ℝ => u - 2*u^2 + 4*u^3/3
  have hd (u : ℝ) : HasDerivAt A ((1-2*u)^2) u := by
    unfold A
    convert ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).const_mul 2)).add
      (((hasDerivAt_pow 3 u).const_mul 4).div_const 3) using 1 <;>
      first | rfl | (dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num [A]

theorem profile_deriv_energy_upper : (∫ u : ℝ, (deriv profile u)^2) ≤ 1/3 := by
  rw [int_to_interval _ (fun u hu => by simp [profile_deriv_zero hu]), ← poly_energy]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (((profile_smooth.continuous_deriv (by simp)).pow 2).intervalIntegrable ..)
    (by apply Continuous.intervalIntegrable; fun_prop) (fun _ hu => profile_deriv_sq_le hu)

end LiLiuFlatMirror

#print axioms LiLiuFlatMirror.profile_smooth
#print axioms LiLiuFlatMirror.profile_zero_of_notMem
#print axioms LiLiuFlatMirror.profile_nonneg
#print axioms LiLiuFlatMirror.abs_profile_le_quarter
#print axioms LiLiuFlatMirror.abs_profile_le_one
#print axioms LiLiuFlatMirror.profile_mass_lower
#print axioms LiLiuFlatMirror.profile_deriv_energy_upper

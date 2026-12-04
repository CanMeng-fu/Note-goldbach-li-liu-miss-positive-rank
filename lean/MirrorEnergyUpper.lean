import LiLiuMirrorPhysical

namespace LiLiuPositiveRank

open MeasureTheory Filter

private theorem weighted_sq_integrable (d : ℝ → ℝ) (hd : Continuous d)
    (hc : HasCompactSupport (fun u => d u ^ 2)) :
    Integrable (fun u : ℝ => u^2 * d u^2) := by
  have hs : Continuous (fun u : ℝ => u^2 * d u^2) := by fun_prop
  apply hs.integrable_of_hasCompactSupport
  simpa only [Pi.mul_def] using hc.mul_left (f := fun u : ℝ => u^2)

private theorem integral_linear_combination {F G : ℝ → ℝ} (hF : Integrable F) (hG : Integrable G)
    (c a b : ℝ) : (∫ u : ℝ, c*(a*F u+b*G u)) = c*(a*(∫ u, F u)+b*(∫ u, G u)) := by
  rw [integral_const_mul, integral_add (hF.const_mul a) (hG.const_mul b),
    integral_const_mul, integral_const_mul]

/-- Reflection makes the energy with multiplier u² equal to its reflected
version. Their average on the central interval is at most 17/64. -/
theorem symmetric_weighted_deriv_energy_le {f : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcsup : tsupport f ⊆ Set.Icc (3/8 : ℝ) (5/8))
    (href : ∀ u, f (1-u) = f u) :
    (∫ u : ℝ, u^2 * (deriv f u)^2) ≤ (17/64 : ℝ) * (∫ u : ℝ, (deriv f u)^2) := by
  let d := deriv f
  have hd : Continuous d := hs.continuous_deriv (by simp)
  have hcf : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hcsup
  have hc : HasCompactSupport d := hcf.deriv
  have hcs : HasCompactSupport (fun u => d u ^ 2) := by
    simpa only [sq, Pi.mul_def] using hc.mul_right (f' := d)
  have hi : Integrable (fun u => d u ^ 2) := (hd.pow 2).integrable_of_hasCompactSupport hcs
  let g := fun u : ℝ => u^2 * d u^2
  have hg : Integrable g := weighted_sq_integrable d hd hcs
  have hanti (u : ℝ) : d (1-u) = -d u := by
    have heq : (fun v => f (1-v)) = f := funext href
    have hdf := (hs.differentiable (by simp) (1-u)).hasDerivAt
    have hcomp := hdf.comp u ((hasDerivAt_id u).const_sub 1)
    change HasDerivAt (fun v => f (1-v)) (d (1-u) * -1) u at hcomp
    rw [heq] at hcomp
    have he := hcomp.deriv
    change d u = _ at he
    linarith
  have hpt (u : ℝ) : g u + g (1-u) ≤ (2*(17/64 : ℝ)) * d u^2 := by
    dsimp only [g]
    rw [hanti u, neg_sq]
    by_cases hu : u ∈ Set.Icc (3/8 : ℝ) (5/8)
    · have hav : u^2 + (1-u)^2 ≤ 2*(17/64 : ℝ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)]
      simpa [add_mul] using mul_le_mul_of_nonneg_right hav (sq_nonneg (d u))
    · have hz : d u = 0 := deriv_of_notMem_tsupport (fun h => hu (hcsup h))
      simp [hz]
  have hm := integral_mono (hg.add (hg.comp_sub_left 1)) (hi.const_mul (2*(17/64 : ℝ))) hpt
  change (∫ u : ℝ, g u + g (1-u)) ≤ (∫ u : ℝ, (2*(17/64 : ℝ))*d u^2) at hm
  rw [integral_add hg (hg.comp_sub_left 1), integral_sub_left_eq_self g volume 1, integral_const_mul] at hm
  change (∫ u : ℝ, g u) ≤ (17/64 : ℝ) * (∫ u : ℝ, d u^2)
  linarith

/-- Physical Hardy energy of a unit mirror direction with the exact
reflection-averaged derivative coefficient. -/
theorem mirrorTest_physicalEnergy_young {N r : ℕ} (hN : 1 < N) (hr : 0 < r)
    (x : Fin (2*r) → ℝ) (hx : (∑ i, x i ^ 2) = 1) {ε : ℝ} (hε : 0 < ε) :
    physicalEnergy N (mirrorTest r x) ≤ Real.exp 2 / (2*Real.pi) *
      ((1+ε⁻¹)/4 + (1+ε)*(17/64)*256*(r:ℝ)^2*(∫ v : ℝ, deriv mirrorProfile v ^ 2) /
        (∫ v : ℝ, mirrorProfile v ^ 2)) := by
  let f := mirrorTest r x
  let d := deriv f
  have hs := mirrorTest_smooth x
  have hc := mirrorTest_compact hr x
  have hd : Continuous d := hs.continuous_deriv (by simp)
  have hi : Integrable (fun u => f u^2) := (hs.continuous.pow 2).integrable_of_hasCompactSupport
    (by simpa [sq] using hc.mul_right (f' := f))
  have hcs : HasCompactSupport (fun u => d u^2) := by
    simpa only [sq, Pi.mul_def, d, f] using hc.deriv.mul_right (f' := d)
  have hgi := weighted_sq_integrable d hd hcs
  let a := (1+ε⁻¹)/4
  let b := 1+ε
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hy (z w : ℝ) : (z/2-w)^2 ≤ a*z^2+b*w^2 := by
    apply (mul_le_mul_iff_right₀ hε).mp
    dsimp [a,b]
    field_simp
    nlinarith only [sq_nonneg (z+2*ε*w)]
  have hpt (u : ℝ) : physicalWeight N u * (f u/2-u*d u)^2 ≤
      Real.exp 2 * (a*f u^2 + b*(u^2*d u^2)) := by
    by_cases hu : u ∈ Set.Icc (3/8 : ℝ) (5/8)
    · apply (mul_le_mul_of_nonneg_right
        (physicalWeight_le_exp_two hN (by linarith [hu.1]) (by linarith [hu.2])) (sq_nonneg _)).trans
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_pow] using hy (f u) (u*d u)) (Real.exp_nonneg _)
    · have hz : f u = 0 := mirrorTest_eq_zero_of_outside hr x hu
      have hz' : d u = 0 := mirrorTest_deriv_off hr x hu
      simp [hz, hz']
  have hm := integral_mono_of_nonneg
    (f := fun u : ℝ => physicalWeight N u * (f u/2-u*d u)^2)
    (Eventually.of_forall (fun _ => mul_nonneg (by unfold physicalWeight; positivity) (sq_nonneg _)))
    (((hi.const_mul a).add (hgi.const_mul b)).const_mul (Real.exp 2)) (Eventually.of_forall hpt)
  have hsum := hm.trans_eq (integral_linear_combination hi hgi (Real.exp 2) a b)
  have hsup : tsupport f ⊆ Set.Icc (3/8:ℝ) (5/8) := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    exact by_contra (fun h => hu (mirrorTest_eq_zero_of_outside hr x h))
  have hav := symmetric_weighted_deriv_energy_le hs hsup (mirrorTest_reflect x)
  have mass : (∫ u : ℝ, f u^2) = 1 := (mirrorTest_mass hr x).trans hx
  have den := mirrorTest_deriv_energy hr x
  rw [hx, mul_one] at den
  change (∫ u : ℝ, u^2*d u^2) ≤ (17/64 : ℝ) * (∫ u : ℝ, d u^2) at hav
  change (∫ u : ℝ, d u^2) = _ at den
  rw [den] at hav
  rw [mass, mul_one] at hsum
  unfold physicalEnergy
  apply (div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ 2*Real.pi)).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hav hb) a) (Real.exp_nonneg _))
      (by positivity : 0 ≤ 2*Real.pi)).trans_eq
  dsimp [a,b]
  ring

/-- The integrated mixed term contributes one half of the mass. Reflection bounds the remaining
weighted derivative term on the central interval. -/
theorem symmetric_physicalEnergy_le {N : ℕ} {f : ℝ → ℝ} (hN : 1 < N)
    (hs : ContDiff ℝ (⊤ : ℕ∞) f) (hcsup : tsupport f ⊆ Set.Icc (3/8 : ℝ) (5/8))
    (href : ∀ u, f (1-u) = f u) :
    physicalEnergy N f ≤ Real.exp 2 / (2*Real.pi) *
      ((3/4)*(∫ u : ℝ, f u^2) + (17/64)*(∫ u : ℝ, deriv f u^2)) := by
  let F := fun u : ℝ => f u^2
  let D := fun u : ℝ => u^2*(deriv f u)^2
  let P := fun u : ℝ => u * f u^2
  let H := fun u : ℝ => (f u/2 - u*deriv f u)^2
  have hcf : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hcsup
  have hcF : HasCompactSupport F := by simpa only [F,sq,Pi.mul_def] using hcf.mul_right (f' := f)
  have hFi : Integrable F := (hs.continuous.pow 2).integrable_of_hasCompactSupport hcF
  have hcD : HasCompactSupport (fun u => (deriv f u)^2) := by
    simpa only [sq,Pi.mul_def] using hcf.deriv.mul_right (f' := deriv f)
  have hDi : Integrable D := weighted_sq_integrable (deriv f) (hs.continuous_deriv (by simp)) hcD
  have hsP : ContDiff ℝ (⊤ : ℕ∞) P := contDiff_id.mul (hs.pow 2)
  have hcP : HasCompactSupport P := hcF.mul_left (f := id)
  have hdPi : Integrable (deriv P) :=
    (hsP.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcP.deriv
  have hzP : (∫ u : ℝ, deriv P u) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun u => (hsP.differentiable (by simp) u).hasDerivAt) hdPi
      (hsP.continuous.integrable_of_hasCompactSupport hcP)
  have hPder (u : ℝ) : deriv P u = f u^2 + u*(2*f u*deriv f u) := by
    have hd := ((hasDerivAt_id u).mul (((hs.differentiable (by simp) u).hasDerivAt).pow 2)).deriv
    simpa [P, Pi.mul_def, Pi.pow_def, id_def] using hd
  have hpoint : H = fun u : ℝ => ((3/4)*F u + D u) - (1/2)*deriv P u := by
    funext u
    dsimp [H,F,D]
    rw [hPder]
    ring
  have hHi : Integrable H := hpoint ▸ ((hFi.const_mul (3/4)).add hDi).sub (hdPi.const_mul (1/2))
  have hHexact : (∫ u : ℝ, H u) = (3/4)*(∫ u, F u) + ∫ u, D u := by
    have hi : Integrable (fun u => (3/4 : ℝ)*F u + D u) := (hFi.const_mul _).add hDi
    rw [hpoint]
    change (∫ u, (3/4)*F u + D u - (1/2)*deriv P u) = _
    rw [integral_sub hi (hdPi.const_mul (1/2)), integral_add (hFi.const_mul (3/4)) hDi,
      integral_const_mul, integral_const_mul, hzP]
    ring
  have hwt (u : ℝ) : physicalWeight N u * H u ≤ Real.exp 2 * H u := by
    by_cases hu : u ∈ Set.Icc (3/8 : ℝ) (5/8)
    · exact mul_le_mul_of_nonneg_right
        (physicalWeight_le_exp_two hN (by linarith [hu.1]) (by linarith [hu.2])) (sq_nonneg _)
    · have hnot : u ∉ tsupport f := fun h => hu (hcsup h)
      have hfz : f u = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [H, hfz, deriv_of_notMem_tsupport hnot]
  have hm := integral_mono_of_nonneg (f := fun u => physicalWeight N u * H u)
    (.of_forall (fun _ => mul_nonneg (by unfold physicalWeight; positivity) (sq_nonneg _)))
    (hHi.const_mul (Real.exp 2)) (.of_forall hwt)
  change (∫ u, physicalWeight N u * H u) ≤ ∫ u, Real.exp 2 * H u at hm
  rw [integral_const_mul, hHexact] at hm
  have hdBound := symmetric_weighted_deriv_energy_le hs hcsup href
  change (∫ u, D u) ≤ _ at hdBound
  unfold physicalEnergy
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ 2*Real.pi)).trans
  calc
    _ ≤ Real.exp 2 * ((3/4)*(∫ u, F u)+(17/64)*(∫ u, deriv f u^2)) / (2*Real.pi) := by
      gcongr
    _ = _ := by ring

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.mirrorTest_physicalEnergy_young
#print axioms LiLiuPositiveRank.symmetric_weighted_deriv_energy_le
#print axioms LiLiuPositiveRank.symmetric_physicalEnergy_le

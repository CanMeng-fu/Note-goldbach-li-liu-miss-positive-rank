import ConditionalGoldbach.Proofs.SpectralPerronIntegral

noncomputable section
open Complex ConditionalGoldbach MeasureTheory
open scoped FourierTransform

namespace LiLiuRemoteSelberg

def productPerronKernel (d t : ℝ) : ℂ := ((line d (2 * Real.pi * t))⁻¹)^2

theorem productPerronKernel_norm_le {d : ℝ} (hd : 1 ≤ d) (t : ℝ) :
    ‖productPerronKernel d t‖ ≤ (1 + t^2)⁻¹ := by
  rw [productPerronKernel, norm_pow, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
  apply inv_anti₀ (by positivity)
  simp [line]
  have hπ : 1 ≤ (2 * Real.pi)^2 := one_le_pow₀ (by linarith [Real.two_le_pi])
  have hd2 : 1 ≤ d^2 := one_le_pow₀ hd
  nlinarith only [hd2, mul_le_mul_of_nonneg_right hπ (sq_nonneg t)]

theorem productPerronHinge_integrable {d : ℝ} (hd : 0 < d) (b y : ℝ) :
    Integrable (fun t : ℝ => Complex.exp ((2 * Real.pi * (t * (y - b)) : ℝ) * I) *
      productPerronKernel d t) := by
  have hk : Integrable (productPerronKernel d) := perronCauchySquare_integrable hd
  apply hk.bdd_mul (c := 1) (by fun_prop)
  filter_upwards [] with t
  exact (Complex.norm_exp_ofReal_mul_I _).le

theorem productPerronHinge_integral {d : ℝ} (hd : 0 < d) (b y : ℝ) :
    (∫ t : ℝ, Complex.exp ((2 * Real.pi * (t * (y - b)) : ℝ) * I) *
      productPerronKernel d t) =
      ((max (y - b) 0 : ℝ) : ℂ) * Complex.exp (-((d * (y - b) : ℝ) : ℂ)) := by
  have hh := perronCauchySquare_fourierInv hd (y - b)
  rw [Real.fourierInv_eq'] at hh
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards [] with t
  apply congrArg₂ (· * ·) ?_ rfl
  apply congrArg Complex.exp
  push_cast
  ring

def productPhase (t x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * (t * x) : ℝ) * I)

theorem product_hinge_sum {ι : Type*} (T : Finset ι) (a : ι → ℂ) (x : ι → ℝ)
    {d : ℝ} (hd : 0 < d) (b : ℝ) :
    (∑ i ∈ T, a i * ((Real.exp (-d * x i) * max (x i - b) 0 : ℝ) : ℂ)) =
      (Real.exp (-d * b) : ℂ) * ∫ t : ℝ, (productPerronKernel d t * productPhase t (-b)) *
        (∑ i ∈ T, a i * productPhase t (x i)) := by
  classical
  have hphase (t y : ℝ) : productPhase t (-b) * productPhase t y = productPhase t (y - b) := by
    unfold productPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsplit (t : ℝ) :
      (productPerronKernel d t * productPhase t (-b)) * (∑ i ∈ T, a i * productPhase t (x i)) =
      ∑ i ∈ T, a i * (productPhase t (x i - b) * productPerronKernel d t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hphase]
    ring
  simp_rw [hsplit, productPhase]
  rw [integral_finsetSum _ (fun i _ => (productPerronHinge_integrable hd b (x i)).const_mul (a i)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, productPerronHinge_integral hd b (x i)]
  have hfactor : (Real.exp (-d * x i) : ℂ) =
      (Real.exp (-d * b) : ℂ) * Complex.exp (-((d * (x i - b) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Complex.ofReal_mul, hfactor]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.productPerronHinge_integrable
#print axioms LiLiuRemoteSelberg.productPerronHinge_integral
#print axioms LiLiuRemoteSelberg.product_hinge_sum
#print axioms LiLiuRemoteSelberg.productPerronKernel_norm_le

import RemoteProductPerronHinge

noncomputable section
open MeasureTheory Finset

namespace LiLiuRemoteSelberg

/-- A line at real part d suppresses a product-frequency hinge above b.
The majorant is the sum of the two translated column energies. -/
theorem product_hinge_bound {ι : Type*} (T : Finset ι) (a : ι → ℂ) (x : ι → ℝ)
    {d : ℝ} (hd : 1≤d) (b : ℝ) (F G : ℝ → ℝ)
    (hFG : ∀ y, ‖∑ i ∈ T, a i * productPhase y (x i)‖ ≤ F y*G y)
    (hF : Integrable (fun y : ℝ => (F y)^2/(1+y^2)))
    (hG : Integrable (fun y : ℝ => (G y)^2/(1+y^2))) :
    ‖∑ i ∈ T, a i * ((Real.exp (-d*x i)*max (x i-b) 0 : ℝ):ℂ)‖ ≤ Real.exp (-d*b)*
      ((∫ y : ℝ, (F y)^2/(1+y^2))+(∫ y : ℝ, (G y)^2/(1+y^2)))/2 := by
  rw [product_hinge_sum T a x (zero_lt_one.trans_le hd) b,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  let B (y : ℝ) := ((F y)^2/(1+y^2)+(G y)^2/(1+y^2))/2
  have hi : Integrable B := (hF.add hG).div_const 2
  have hm (y : ℝ) :
      ‖productPerronKernel d y * productPhase y (-b) *
        (∑ i ∈ T, a i*productPhase y (x i))‖ ≤ B y := by
    have hp : ‖productPhase y (-b)‖=1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul,norm_mul,hp,mul_one]
    have hmean : F y*G y≤((F y)^2+(G y)^2)/2 := by linarith only [sq_nonneg (F y-G y)]
    have h := mul_le_mul (productPerronKernel_norm_le hd y) ((hFG y).trans hmean)
      (norm_nonneg _) (inv_nonneg.mpr (by positivity))
    exact h.trans_eq (by dsimp only [B]; ring)
  have hh := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hm)
  exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq (by
    dsimp only [B]
    rw [integral_div,integral_add hF hG]
    ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.product_hinge_bound

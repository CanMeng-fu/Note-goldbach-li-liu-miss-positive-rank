import RemoteSelbergGridEntries
import RemotePeriodGram
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Complex ConditionalGoldbach Finset MeasureTheory Set
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem cauchy_norm_sq {r : ℕ} (z f : Fin r → ℂ) :
    ((‖∑ i, z i*f i‖^2:ℝ):ℂ) = ∑ i, ∑ j, (z i*conj (z j))*(f i*conj (f j)) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum]
  simp only [map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A full orthogonality period in the Laplace representation of the Cauchy
kernel gives a lower bound independent of the number of grid points. -/
theorem cauchy_grid_lower {r : ℕ} {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (z : EuclideanSpace ℂ (Fin r)) :
    (L/c)*Real.exp (-2)*‖z‖^2 ≤ (∑ i, ∑ j, z i*conj (z j) /
      (gridPoint c L i.val + conj (gridPoint c L j.val))).re := by
  classical
  let h := L/c
  let σ := c/L
  let phase (i : Fin r) (t : ℝ) := -2*(Real.pi:ℂ)*I*(i.val:ℂ)*t/(h:ℂ)
  let F (t : ℝ) := ∑ i, z i*Complex.exp (phase i t)
  let W (t : ℝ) := Real.exp (-2*σ*t)*‖F t‖^2
  let w (i j : Fin r) := gridPoint c L i.val + conj (gridPoint c L j.val)
  let Q (i j : Fin r) (t : ℝ) := (z i*conj (z j))*Complex.exp (-(w i j)*(t:ℂ))
  have hh : 0 < h := div_pos hL hc
  have hσ : 0 < σ := div_pos hc hL
  have hσh : σ*h=1 := by dsimp [σ,h]; field_simp
  have hcombine (i j : Fin r) (t : ℝ) :
      (Real.exp (-2*σ*t):ℂ)*(Complex.exp (phase i t)*conj (Complex.exp (phase j t))) =
      Complex.exp (-(w i j)*(t:ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [phase,h,σ,w]
    rw [gridPoint_pair]
    simp only [gridGap, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_ofNat, map_mul,
      map_div₀, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne', Complex.ofReal_ne_zero.mpr hL.ne']
    <;> ring
  have hpoint (t : ℝ) : (W t:ℂ) = ∑ i, ∑ j, Q i j t := by
    dsimp only [W,F]
    rw [Complex.ofReal_mul, cauchy_norm_sq]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm,hcombine]
  have hneg (i j : Fin r) : (-(w i j)).re < 0 := by
    simp [w,gridPoint,ConditionalGoldbach.line]
    positivity
  have hi (i j : Fin r) : IntegrableOn (Q i j) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (hneg i j) 0).const_mul _
  have hiSum : IntegrableOn (fun t => ∑ i, ∑ j, Q i j t) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  have hiW : IntegrableOn W (Ioi 0) :=
    hiSum.re.congr (Filter.Eventually.of_forall fun t => (congrArg Complex.re (hpoint t)).symm)
  have hint : (↑(∫ t in Ioi (0:ℝ), W t):ℂ) = ∑ i, ∑ j, z i*conj (z j)/w i j := by
    rw [← integral_complex_ofReal]
    simp_rw [hpoint]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    apply sum_congr rfl
    intro j _
    dsimp only [Q]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (hneg i j) 0]
    simp [div_eq_mul_inv]
  have hF : Continuous F := by dsimp [F,phase]; fun_prop
  have hW : Continuous W := by dsimp only [W]; fun_prop
  have hper : (∫ t in (0:ℝ)..h, ‖F t‖^2) = h * ∑ i, ‖z i‖^2 := by
    have hp := LiLiuRemotePeriod.integral_period_gram univ (fun i : Fin r => (i.val:ℤ))
      (by intro i j e; change (i.val:ℤ) = (j.val:ℤ) at e
          exact Fin.ext (by exact_mod_cast e)) (fun i => z i) 0 h hh
    simpa [F,phase] using hp
  have hfloor : (∫ t in (0:ℝ)..h, Real.exp (-2)*‖F t‖^2) ≤ ∫ t in (0:ℝ)..h, W t := by
    apply intervalIntegral.integral_mono_on hh.le
      ((continuous_const.mul (hF.norm.pow 2)).intervalIntegrable _ _) (hW.intervalIntegrable _ _)
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left ht.2 hσ.le, hσh]
  have hrest : (∫ t in (0:ℝ)..h, W t) ≤ ∫ t in Ioi (0:ℝ), W t := by
    rw [intervalIntegral.integral_of_le hh.le]
    apply setIntegral_mono_set hiW
    · exact Filter.Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    · exact Filter.Eventually.of_forall fun _ ht => ht.1
  rw [intervalIntegral.integral_const_mul, hper] at hfloor
  calc
    _ = Real.exp (-2)*(h*∑ i, ‖z i‖^2) := by rw [EuclideanSpace.norm_sq_eq]; dsimp only [h]; ring
    _ ≤ _ := hfloor.trans hrest
    _ = _ := congrArg Complex.re hint

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.cauchy_grid_lower

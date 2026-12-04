import Mathlib

noncomputable section
open Complex Finset Set MeasureTheory

namespace LiLiuRemoteSelberg

def primeLog (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

private theorem prefix_primeLog (t : ℝ) : ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, primeLog n = (Chebyshev.theta t : ℂ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  push_cast
  simp only [primeLog, apply_ite Complex.ofReal, Complex.ofReal_zero]

/-- Partial summation on a band with arbitrary real endpoints. The error is
relative to dt, so that a band of polynomial length costs only log(B/A). -/
theorem band_prime_abel {A B ε F D : ℝ} (hA : 0 < A) (hab : A ≤ B) (he : 0 ≤ ε)
    (f df : ℝ → ℂ) (hf : ∀ t ∈ Set.Icc A B, HasDerivAt f (df t) t)
    (hd : ContinuousOn df (Set.Icc A B))
    (hp : ∀ t ∈ Set.Icc A B, |Chebyshev.theta t-t| ≤ ε*t)
    (hF : ∀ t ∈ Set.Icc A B, ‖f t‖ * t ≤ F)
    (hD : ∀ t ∈ Set.Icc A B, ‖df t‖ * t^2 ≤ D) :
    ‖(∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f n * primeLog n) - ∫ t in A..B, f t‖ ≤
      ε*(2*F+D*Real.log (B/A)) := by
  have fd : Set.EqOn (deriv f) df (Set.Icc A B) := fun t ht => (hf t ht).deriv
  have hfi : ContinuousOn f (Set.Icc A B) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hfdi : IntegrableOn (deriv f) (Set.Icc A B) := (hd.congr fd).integrableOn_Icc
  have hsum := sum_mul_eq_sub_sub_integral_mul primeLog hA.le hab (fun t ht => (hf t ht).differentiableAt) hfdi
  simp only [prefix_primeLog, ← intervalIntegral.integral_of_le hab] at hsum
  have htheta : IntervalIntegrable (fun t => deriv f t * (Chebyshev.theta t : ℂ)) volume A B := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    simpa only [prefix_primeLog] using integrableOn_mul_sum_Icc primeLog (m:=0) hA.le hfdi
  have hfint : IntervalIntegrable f volume A B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi.integrableOn_Icc
  have hlin : IntervalIntegrable (fun t : ℝ => deriv f t * (t:ℂ)) volume A B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hd.congr fd).mul continuous_ofReal.continuousOn).integrableOn_Icc
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub (a:=A) (b:=B) (u:=f) (u':=deriv f)
    (v:=fun t : ℝ => (t:ℂ)) (v':=fun _ => (1:ℂ))
    (fun t ht => (hf t (by simpa only [Set.uIcc_of_le hab] using ht)).differentiableAt.hasDerivAt)
    (fun t _ => Complex.ofRealCLM.hasDerivAt) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfdi)
    (continuous_const.intervalIntegrable ..)
  simp only [mul_one] at hparts
  rw [intervalIntegral.integral_add hlin hfint] at hparts
  have hn : ‖∫ t in A..B, deriv f t * ((Chebyshev.theta t : ℂ) - (t:ℂ))‖ ≤
      ε*D*Real.log (B/A) := by
    have hupper : ∀ t ∈ Set.Ioc A B, ‖deriv f t*((Chebyshev.theta t:ℂ)-(t:ℂ))‖ ≤ ε*D*t⁻¹ := by
      intro t ht
      have hi : t ∈ Set.Icc A B := ⟨ht.1.le,ht.2⟩
      have ht0 := hA.trans ht.1
      rw [fd hi, norm_mul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ ‖df t‖ * (ε*t) := mul_le_mul_of_nonneg_left (hp t hi) (norm_nonneg _)
        _ ≤ _ := by
          rw [← div_eq_mul_inv, le_div_iff₀ ht0]
          convert mul_le_mul_of_nonneg_left (hD t hi) he using 1; ring
    have ha : 0 ∉ Set.uIcc A B := by rw [Set.uIcc_of_le hab]; exact fun h => hA.not_ge h.1
    have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume A B :=
      (continuousOn_inv₀.mono (fun _ ht h => ha (h ▸ ht))).intervalIntegrable
    have hb := intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hupper)
      (hinv.const_mul (ε*D))
    rw [intervalIntegral.integral_const_mul, integral_inv ha] at hb
    exact hb
  have hid : (∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f n*primeLog n) - (∫ t in A..B, f t) =
      f B * ((Chebyshev.theta B:ℂ)-B) - f A * ((Chebyshev.theta A:ℂ)-A) -
        ∫ t in A..B, deriv f t * ((Chebyshev.theta t:ℂ)-(t:ℂ)) := by
    simp_rw [mul_sub, intervalIntegral.integral_sub htheta hlin]
    linear_combination hsum-hparts
  have endpt (t : ℝ) (ht : t ∈ Set.Icc A B) :
      ‖f t*((Chebyshev.theta t:ℂ)-t)‖ ≤ ε*F := by
    rw [norm_mul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ‖f t‖*(ε*t) := mul_le_mul_of_nonneg_left (hp t ht) (norm_nonneg _)
      _ = ε*(‖f t‖*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hF t ht) he
  rw [hid]
  apply (norm_sub_le _ _).trans
  have hb := endpt B ⟨hab,le_rfl⟩
  have ha := endpt A ⟨le_rfl,hab⟩
  linarith only [norm_sub_le (f B*((Chebyshev.theta B:ℂ)-B)) (f A*((Chebyshev.theta A:ℂ)-A)),hb,ha,hn]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.band_prime_abel

import RemoteRieszInversionSum
import RemoteRieszDirichlet
import RemoteRieszShift

noncomputable section
open Complex ConditionalGoldbach Finset LiLiuRemotePole

namespace LiLiuRemoteRiesz

/-- Dirichlet polynomial cut off at n ≤ X, with the quadratic Riesz weight. -/
def primePolynomial {N : ℕ} (χ : Character N) (s : ℂ) (X : ℝ) : ℂ :=
  -(∑ n ∈ range ⌊X⌋₊, shiftedCoeff χ s (n+1) * rieszWeight (((n:ℝ)+1)/X))

theorem right_contour_eq_polynomial {N : ℕ} [NeZero N] (χ : Character N) {s : ℂ}
    (hs : 0 < s.re) {X : ℝ} (hX : 1 ≤ X) :
    verticalMellin (3/4) (differenceIntegrand X (logDerivative χ) s) =
      primePolynomial χ s X - logDerivative χ s * rieszWeight (1/X) := by
  have hx := zero_lt_one.trans_le hX
  have h := riesz_inversion_tsum (by norm_num : 0 < (3/4:ℝ))
    (fun n : ℕ => ((n:ℝ)+1)/X) (sampleCoeff χ s) (fun _ => by positivity)
    (sampleCoeff_summable χ s hX (by linarith))
  have herr (t : ℝ) :
      (∑' n : ℕ, sampleCoeff χ s n * ((((n:ℝ)+1)/X : ℝ):ℂ)^(-line (3/4) t) *
        rieszKernel (line (3/4) t)) = differenceIntegrand X (logDerivative χ) s (line (3/4) t) := by
    rw [tsum_mul_right, sampleCoeff_tsum (b:=3/4) χ s hX (by linarith) (by simp [line])]
    rfl
  unfold verticalMellin at h ⊢
  simp_rw [herr] at h
  rw [← h, tsum_eq_sum (s := range ⌊X⌋₊)]
  · simp only [sampleCoeff, sub_mul, neg_mul, sum_sub_distrib, sum_neg_distrib, primePolynomial]
    congr 1
    simp [ite_mul, not_lt.mpr hX]
  · intro n hn
    have hn' : ⌊X⌋₊ ≤ n := by simpa only [mem_range, not_lt] using hn
    have hlt : X < (n:ℝ)+1 := (Nat.lt_floor_add_one X).trans_le (by exact_mod_cast Nat.succ_le_succ hn')
    have hu : ¬ (((n:ℝ)+1)/X) ∈ Set.Icc (0:ℝ) 1 := by
      intro hmem
      exact (not_lt_of_ge ((div_le_one hx).mp hmem.2)) hlt
    simp [rieszWeight, Set.indicator_of_notMem hu]

/-- The corrected finite polynomial approximates the true logarithmic derivative
uniformly in the nonprincipal character under GRH for this modulus. -/
theorem primePolynomial_approx {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hGRH : GRH N)
    (χ : Character N) (hχ : χ ≠ 1) {δ X : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1/8) (hX : 2 ≤ X) (t : ℝ) :
    ‖logDerivative χ (line (2*δ) t) - primePolynomial χ (line (2*δ) t) X / rieszWeight (1/X)‖ ≤
      (4*7168/Real.pi)*X^(-δ)/δ^3*(Real.log (34*((N:ℝ)*(|t|+2)))+1) := by
  let s := line (2*δ) t
  let w := rieszWeight (1/X)
  have hx : 0 < X := by linarith
  have hhalf : 1/X ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hX
  have hr : 1/4 ≤ ‖w‖ := by
    have hm : 1/X ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by linarith⟩
    dsimp only [w, rieszWeight]
    rw [Set.indicator_of_mem hm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [sq_nonneg ((1:ℝ)/2-1/X)]
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖w‖ ≠ 0)
  have hb := character_difference_bound hδ hh (by linarith : 1 ≤ X) hN hGRH χ hχ t
  rw [right_contour_eq_polynomial χ (by simp [line]; linarith) (by linarith)] at hb
  change ‖primePolynomial χ s X - logDerivative χ s*w‖ ≤ _ at hb
  change ‖logDerivative χ s - primePolynomial χ s X / w‖ ≤ _
  rw [← mul_div_cancel_right₀ (logDerivative χ s) hw, ← sub_div, norm_div, norm_sub_rev]
  calc
    _ ≤ ((7168/Real.pi)*X^(-δ)/δ^3*(Real.log (34*((N:ℝ)*(|t|+2)))+1)) / ‖w‖ :=
      div_le_div_of_nonneg_right hb (norm_nonneg _)
    _ ≤ ((7168/Real.pi)*X^(-δ)/δ^3*(Real.log (34*((N:ℝ)*(|t|+2)))+1)) / (1/4) := by
      have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
      have hl : 0 ≤ Real.log (34*((N:ℝ)*(|t|+2))) := by
        apply Real.log_nonneg
        nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (abs_nonneg t)]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hr
    _ = _ := by ring

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.right_contour_eq_polynomial
#print axioms LiLiuRemoteRiesz.primePolynomial_approx

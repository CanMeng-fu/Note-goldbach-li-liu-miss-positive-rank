import ConditionalGoldbach.Proofs.MellinProjection

open ConditionalGoldbach Complex

namespace LiLiuRemotePole

noncomputable def shiftedCoeff {N : ℕ} (χ : Character N) (s : ℂ) (n : ℕ) : ℂ :=
  (mangoldt n : ℂ) * χ n / (n : ℂ)^(1/2+s)

/-- The zero-index term subtracts the reference value at the first sample, of height one. -/
noncomputable def sampleCoeff {N : ℕ} [NeZero N] (χ : Character N) (s : ℂ) (n : ℕ) : ℂ :=
  -(shiftedCoeff χ s (n+1)) - (if n = 0 then logDerivative χ s else 0)

private theorem power_rescale {u X : ℝ} (hu : 0 < u) (hX : 0 < X) (z : ℂ) :
    ((u/X : ℝ) : ℂ)^(-z) = (X:ℂ)^z/(u:ℂ)^z := by
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hu.le hX.le,
    Complex.cpow_neg,Complex.cpow_neg,inv_div_inv]

private theorem shiftedCoeff_rescale {N : ℕ} (χ : Character N) (s z : ℂ) {X : ℝ}
    (hX : 0 < X) (n : ℕ) (hn : 0 < n) :
    shiftedCoeff χ s n * (((n:ℝ)/X : ℝ):ℂ)^(-z) = (X:ℂ)^z * shiftedCoeff χ (s+z) n := by
  rw [power_rescale (Nat.cast_pos.mpr hn) hX, Complex.ofReal_natCast]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [shiftedCoeff, ← add_assoc, Complex.cpow_add _ _ hn0]
  ring

/-- The corrected Dirichlet coefficients sum to the dilated difference of log derivatives. -/
theorem sampleCoeff_hasSum {N : ℕ} [NeZero N] (χ : Character N) (s : ℂ)
    {X : ℝ} (hX : 0 < X) {z : ℂ} (hs : 1/2 < s.re + z.re) :
    HasSum (fun n : ℕ => sampleCoeff χ s n * (((n+1:ℝ)/X:ℝ):ℂ)^(-z))
      ((X:ℂ)^z * (logDerivative χ (s+z) - logDerivative χ s)) := by
  have hz : 1/2 < (s+z).re := hs
  have habs : Summable (shiftedCoeff χ (s+z)) := summable_logDerivative_terms χ hz
  have hadd : Summable (fun n : ℕ => shiftedCoeff χ (s+z) (n+1)) :=
    (summable_nat_add_iff 1).2 habs
  have hsum : -(∑' n : ℕ, shiftedCoeff χ (s+z) (n+1)) = logDerivative χ (s+z) := by
    rw [logDerivative_eq_neg_tsum χ hz]
    change _ = -(∑' n, shiftedCoeff χ (s+z) n)
    rw [habs.tsum_eq_zero_add]
    simp [shiftedCoeff, mangoldt]
  have hdir := hadd.hasSum.neg.mul_left ((X:ℂ)^z)
  rw [hsum] at hdir
  have hone : HasSum (fun n : ℕ => if n=0 then (X:ℂ)^z * logDerivative χ s else 0)
      ((X:ℂ)^z * logDerivative χ s) := by simpa only [eq_comm] using
        (hasSum_ite_eq (0 : ℕ) ((X:ℂ)^z * logDerivative χ s))
  rw [mul_sub]
  apply (hdir.sub hone).congr_fun
  intro n
  have hres := shiftedCoeff_rescale χ s z hX (n+1) (Nat.succ_pos n)
  simp only [Nat.cast_add,Nat.cast_one] at hres
  simp only [sampleCoeff,sub_mul,neg_mul]
  rw [hres]
  by_cases hn : n=0
  · subst n
    have hbase : ((X:ℂ)⁻¹)^(-z) = (X:ℂ)^z := by
      simpa using power_rescale (by norm_num : (0:ℝ)<1) hX z
    simp [hbase,mul_comm]
  · simp [hn]

theorem sampleCoeff_summable {N : ℕ} [NeZero N] (χ : Character N) (s : ℂ)
    {X b : ℝ} (hX : 1 ≤ X) (hs : 1/2 < s.re + b) :
    Summable (fun n : ℕ => ‖sampleCoeff χ s n‖ * ((n+1:ℝ)/X)^(-b)) := by
  have hp : 0 < X := by linarith
  have ht := (sampleCoeff_hasSum χ s hp (z := (b:ℂ)) hs).summable.norm
  apply ht.congr
  intro n
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < (n+1:ℝ)/X)]
  simp

theorem sampleCoeff_tsum {N : ℕ} [NeZero N] (χ : Character N) (s : ℂ)
    {X b : ℝ} (hX : 1 ≤ X) (hs : 1/2 < s.re + b) {z : ℂ} (hz : z.re = b) :
    (∑' n : ℕ, sampleCoeff χ s n * (((n+1:ℝ)/X:ℝ):ℂ)^(-z)) =
      (X:ℂ)^z * (logDerivative χ (s+z) - logDerivative χ s) :=
  (sampleCoeff_hasSum χ s (by linarith : 0 < X) (by simpa only [hz] using hs)).tsum_eq

end LiLiuRemotePole

#print axioms LiLiuRemotePole.sampleCoeff_hasSum
#print axioms LiLiuRemotePole.sampleCoeff_summable
#print axioms LiLiuRemotePole.sampleCoeff_tsum

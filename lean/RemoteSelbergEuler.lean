import ConditionalGoldbach.Proofs.SpectralPerronEuler
import RemoteSelbergEulerScale

noncomputable section
open ConditionalGoldbach MeasureTheory Complex
attribute [local instance] ConditionalGoldbach.conductorNeZero

namespace LiLiuRemoteSelberg

private lemma ratio_le {d : ℕ} [NeZero d] (χ : Character d) {p : ℕ} (hp : p.Prime)
    {u : ℂ} (hu : 1/2 ≤ u.re) : ‖χ p / (p : ℂ)^u‖ ≤ 1/Real.sqrt p := by
  rw [norm_div, Complex.norm_natCast_cpow_of_pos hp.pos]
  apply div_le_div₀ zero_le_one (χ.norm_le_one p) (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos))
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) hu

lemma euler_coefficient_norm_sum {d : ℕ} [NeZero d] (χ : Character d) {p : ℕ} (hp : p.Prime)
    {u : ℂ} (hu : 1/2 ≤ u.re) :
    Summable (fun k : ℕ => ‖(Real.log p : ℂ)*(χ p/(p : ℂ)^u)^(k+1)‖) ∧
      (∑' k : ℕ, ‖(Real.log p : ℂ)*(χ p/(p : ℂ)^u)^(k+1)‖) ≤
        5*(Real.log p / Real.sqrt p) := by
  let q := χ p/(p : ℂ)^u
  have hq := euler_geometric_ratio_norm_le χ hp hu
  change ‖q‖ ≤ 4/5 at hq
  have hsqrt := ratio_le χ hp hu
  change ‖q‖ ≤ 1/Real.sqrt p at hsqrt
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg _
  have hs := ((hasSum_geometric_of_lt_one (norm_nonneg q) (by linarith : ‖q‖ < 1)).mul_left
    ‖q‖).mul_left (Real.log (p : ℝ))
  have he (k : ℕ) : ‖(Real.log p : ℂ)*q^(k+1)‖ = Real.log p*(‖q‖*‖q‖^k) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog,norm_pow,pow_succ]
    ring
  have hs' : HasSum (fun k : ℕ => ‖(Real.log p : ℂ)*q^(k+1)‖)
      (Real.log p*(‖q‖*(1-‖q‖)⁻¹)) := by simpa only [he] using hs
  refine ⟨hs'.summable,hs'.tsum_eq.le.trans ?_⟩
  have hinv : (1-‖q‖)⁻¹ ≤ 5 := by
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1-‖q‖)]
    linarith
  calc
    _ ≤ Real.log p*((1/Real.sqrt p)*5) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hsqrt hinv
        (inv_nonneg.mpr (by linarith)) (by positivity)) hlog
    _ = _ := by ring

lemma euler_correction_term_norm_sharp {d : ℕ} [NeZero d] (χ : Character d) {p : ℕ}
    (hp : p.Prime) {u : ℂ} (hu : 1/2 ≤ u.re) :
    ‖χ p*(Real.log p : ℂ)/((p : ℂ)^u-χ p)‖ ≤ 5*(Real.log p/Real.sqrt p) := by
  have h := euler_correction_geometric_series χ hp hu (v := 0) (by simp)
  simp only [neg_zero, Complex.cpow_zero, mul_one, add_zero] at h
  rw [← h]
  obtain ⟨hs,hb⟩ := euler_coefficient_norm_sum χ hp hu
  exact (norm_tsum_le_tsum_norm hs).trans hb

lemma euler_correction_term_perron_sharp {d : ℕ} [NeZero d] (χ : Character d)
    {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 1/2 ≤ u.re)
    {X c : ℝ} (hX : 1 < X) (hc : 0 < c) :
    ‖∫ t : ℝ, (χ p*(Real.log p : ℂ)/((p : ℂ)^(u+line c (2*Real.pi*t))-χ p)) *
      smoothedPerronKernel X (line c (2*Real.pi*t))‖ ≤ 5*(Real.log p/Real.sqrt p) := by
  obtain ⟨hs,hb⟩ := euler_coefficient_norm_sum χ hp hu
  have hh := perron_summable_coefficients hX hc
    (fun k => (Real.log p : ℂ)*(χ p/(p : ℂ)^u)^(k+1)) (fun k => p^(k+1))
    (fun k => pow_pos hp.pos _) hs
  have he (t : ℝ) := euler_correction_geometric_series χ hp hu
    (v := line c (2*Real.pi*t)) (by simpa [line] using hc.le)
  simp_rw [he] at hh
  rw [hh.2.1]
  exact hh.2.2.trans hb

theorem eulerCorrection_norm_le_sharp {N : ℕ} [NeZero N] (χ : Character N)
    {u : ℂ} (hu : 1/2 ≤ u.re) : ‖eulerCorrection χ u‖ ≤ 5*eulerSize N := by
  classical
  unfold eulerCorrection eulerSize
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hpc : p ∣ χ.conductor
  · simp [hpc]
    positivity
  · simpa only [hpc,not_false_eq_true,ite_true] using
      euler_correction_term_norm_sharp χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) hu

theorem eulerCorrection_perron_integral_sharp {N : ℕ} [NeZero N] (χ : Character N)
    {u : ℂ} (hu : 1/2 ≤ u.re) {X c : ℝ} (hX : 1 < X) (hc : 0 < c) :
    ‖∫ t : ℝ, eulerCorrection χ (u+line c (2*Real.pi*t)) *
      smoothedPerronKernel X (line c (2*Real.pi*t))‖ ≤ 5*eulerSize N := by
  classical
  let F (p : ℕ) (t : ℝ) := (if ¬p ∣ χ.conductor then
    χ.primitiveCharacter p*(Real.log p : ℂ)/((p : ℂ)^(u+line c (2*Real.pi*t))-χ.primitiveCharacter p)
    else 0) * smoothedPerronKernel X (line c (2*Real.pi*t))
  have hi (p : ℕ) (hp : p ∈ N.primeFactors) : Integrable (F p) := by
    by_cases hpc : p ∣ χ.conductor
    · simp [F,hpc]
    · simpa only [F,hpc,not_false_eq_true,ite_true] using
        (euler_correction_term_perron χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) hu hX hc).1
  have he (t : ℝ) : eulerCorrection χ (u+line c (2*Real.pi*t)) *
      smoothedPerronKernel X (line c (2*Real.pi*t)) = ∑ p ∈ N.primeFactors, F p t := by
    simp only [eulerCorrection,F,Finset.sum_mul]
  simp_rw [he]
  rw [integral_finsetSum _ hi, eulerSize, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p hp
  by_cases hpc : p ∣ χ.conductor
  · simp [F,hpc]
    positivity
  · simpa only [F,hpc,not_false_eq_true,ite_true] using
      euler_correction_term_perron_sharp χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) hu hX hc

/-- Absolute error retaining the decay of the Euler correction at every ramified prime. -/
theorem eulerCorrection_perron_error_sharp {N : ℕ} [NeZero N] (χ : Character N)
    {u : ℂ} (hu : 1/2 ≤ u.re) {X c : ℝ} (hX : 1 < X) (hc : 0 < c) :
    ‖eulerCorrection χ u - ∫ t : ℝ, eulerCorrection χ (u+line c (2*Real.pi*t)) *
      smoothedPerronKernel X (line c (2*Real.pi*t))‖ ≤ 10*eulerSize N := by
  exact (norm_sub_le _ _).trans (by linarith only [eulerCorrection_norm_le_sharp χ hu,
    eulerCorrection_perron_integral_sharp χ hu hX hc])

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eulerCorrection_norm_le_sharp
#print axioms LiLiuRemoteSelberg.eulerCorrection_perron_integral_sharp
#print axioms LiLiuRemoteSelberg.eulerCorrection_perron_error_sharp

import LiLiuHardyVector

namespace LiLiuPositiveRank

open MeasureTheory Filter Set Complex
open scoped ComplexConjugate

noncomputable def hardyEval (N : ℕ) (v : Lp ℂ 2 (hardyMeasure N)) (s : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, v τ * Complex.exp (s * τ)

private theorem evalQuotient_le (N : ℕ) (x c τ : ℝ) (hc : c = 1 / Real.log N ∨ c = 1/8) :
    Real.exp (2 * x * τ) / hardyDensity N τ ≤ Real.exp (2 * (x-c) * τ) := by
  apply (div_le_iff₀ (hardyDensity_pos N τ)).mpr
  have he : Real.exp (2 * x * τ) = Real.exp (2 * (x-c) * τ) * Real.exp (2 * c * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rcases hc with rfl | rfl
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem evalQuotient_integrable {N : ℕ} {x : ℝ}
    (hs : x ∈ Ioo (1 / Real.log N) (1 / 8 : ℝ)) :
    Integrable (fun τ : ℝ => Real.exp (2 * x * τ) / hardyDensity N τ) := by
  have hm : Continuous (fun τ : ℝ => Real.exp (2*x*τ) / hardyDensity N τ) :=
    (by fun_prop : Continuous (fun τ : ℝ => Real.exp (2*x*τ))).div
      (hardyDensity_continuous N) (fun τ => (hardyDensity_pos N τ).ne')
  have hl : IntegrableOn (fun τ : ℝ => Real.exp (2*x*τ) / hardyDensity N τ) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic (show 0 < 2 * (x - 1 / Real.log N) by linarith [hs.1]) 0).mono'
      hm.aestronglyMeasurable
    filter_upwards [] with τ
    simpa only [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (hardyDensity_pos N τ))]
      using evalQuotient_le N x _ τ (Or.inl rfl)
  have hr : IntegrableOn (fun τ : ℝ => Real.exp (2*x*τ) / hardyDensity N τ) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (show 2 * (x - 1/8) < 0 by linarith [hs.2]) 0).mono'
      hm.aestronglyMeasurable
    filter_upwards [] with τ
    simpa only [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (hardyDensity_pos N τ))]
      using evalQuotient_le N x _ τ (Or.inr rfl)
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr

private noncomputable def evalDensity (N : ℕ) (s : ℂ) (τ : ℝ) : ℂ :=
  Complex.exp (conj s * τ) / (hardyDensity N τ : ℂ)

private theorem evalDensity_memLp {N : ℕ} {s : ℂ}
    (hs : s.re ∈ Ioo (1 / Real.log N) (1/8 : ℝ)) :
    MemLp (evalDensity N s) 2 (hardyMeasure N) := by
  have hc : Continuous (evalDensity N s) :=
    (by fun_prop : Continuous (fun τ : ℝ => Complex.exp (conj s * τ))).div
      (Complex.continuous_ofReal.comp (hardyDensity_continuous N))
      (fun τ => Complex.ofReal_ne_zero.mpr (hardyDensity_pos N τ).ne')
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  unfold hardyMeasure
  rw [integrable_withDensity_iff (hardyDensity_continuous N).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply (evalQuotient_integrable hs).congr
  filter_upwards [] with τ
  simp only [evalDensity, ENNReal.toReal_ofReal (hardyDensity_pos N τ).le, norm_div,
    Complex.norm_exp, Complex.mul_re, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hardyDensity_pos N τ),
    div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, ← mul_assoc]
  field_simp [(hardyDensity_pos N τ).ne']

private theorem evalDensity_inner_ae {N : ℕ} {s : ℂ}
    (hs : s.re ∈ Ioo (1 / Real.log N) (1/8 : ℝ)) (v : Lp ℂ 2 (hardyMeasure N)) :
    (fun τ : ℝ => inner ℂ (((evalDensity_memLp hs).toLp _) τ) (v τ)) =ᵐ[hardyMeasure N]
      fun τ : ℝ => v τ * (Complex.exp (s * τ) / (hardyDensity N τ : ℂ)) := by
  filter_upwards [(evalDensity_memLp hs).coeFn_toLp] with τ hτ
  rw [hτ]
  simp only [RCLike.inner_apply, evalDensity, map_div₀, ← Complex.exp_conj,
    map_mul, Complex.conj_conj, Complex.conj_ofReal]

private theorem cancel_evalDensity (N : ℕ) (s : ℂ) (τ : ℝ) (u : ℂ) :
    (ENNReal.ofReal (hardyDensity N τ)).toReal •
        (u * (Complex.exp (s * τ) / (hardyDensity N τ : ℂ))) =
      u * Complex.exp (s * τ) := by
  rw [ENNReal.toReal_ofReal (hardyDensity_pos N τ).le, Complex.real_smul]
  field_simp [Complex.ofReal_ne_zero.mpr (hardyDensity_pos N τ).ne']

/-- The unweighted integral in the frozen Fourier–Laplace evaluation exists for every Hardy vector. -/
theorem hardyEval_integrable {N : ℕ} {s : ℂ}
    (hs : s.re ∈ Ioo (1 / Real.log N) (1/8 : ℝ)) (v : Lp ℂ 2 (hardyMeasure N)) :
    Integrable (fun τ : ℝ => v τ * Complex.exp (s * τ)) := by
  have hm := (L2.integrable_inner ((evalDensity_memLp hs).toLp _) v).congr (evalDensity_inner_ae hs v)
  unfold hardyMeasure at hm
  rw [integrable_withDensity_iff_integrable_smul' (hardyDensity_continuous N).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hm
  exact hm.congr (Eventually.of_forall (fun τ => cancel_evalDensity N s τ (v τ)))

noncomputable def hardyEvalVector {N : ℕ} {s : ℂ}
    (hs : s.re ∈ Ioo (1 / Real.log N) (1/8 : ℝ)) : Lp ℂ 2 (hardyMeasure N) :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • (evalDensity_memLp hs).toLp _

/-- The inner product is conjugate-linear in the evaluation vector, as in the frozen statement. -/
theorem hardyEval_eq_inner {N : ℕ} {s : ℂ}
    (hs : s.re ∈ Ioo (1 / Real.log N) (1/8 : ℝ)) (v : Lp ℂ 2 (hardyMeasure N)) :
    hardyEval N v s = inner ℂ (hardyEvalVector hs) v := by
  unfold hardyEval hardyEvalVector
  rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, L2.inner_def,
    integral_congr_ae (evalDensity_inner_ae hs v)]
  congr 1
  unfold hardyMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (hardyDensity_continuous N).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (Eventually.of_forall (fun τ => (cancel_evalDensity N s τ (v τ)).symm))

/-- Each Gram entry of the normalized evaluation vectors is an ordinary Fourier–Laplace integral. -/
theorem hardyEval_of_evalVector {N : ℕ} {s z : ℂ}
    (_hs : s.re ∈ Ioo (1 / Real.log N) (1/8 : ℝ))
    (hz : z.re ∈ Ioo (1 / Real.log N) (1/8 : ℝ)) :
    hardyEval N (hardyEvalVector hz) s =
      (∫ τ : ℝ, Complex.exp ((s + star z) * τ) / (hardyDensity N τ : ℂ)) /
        (2 * Real.pi : ℝ) := by
  let c : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)⁻¹
  have hac : (volume : Measure ℝ) ≪ hardyMeasure N :=
    withDensity_absolutelyContinuous' (hardyDensity_continuous N).measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall (fun τ => (ENNReal.ofReal_pos.mpr (hardyDensity_pos N τ)).ne'))
  have hae : (fun τ : ℝ => (hardyEvalVector hz) τ * Complex.exp (s * τ)) =ᵐ[volume]
      fun τ : ℝ => c * (Complex.exp ((s + star z) * τ) / (hardyDensity N τ : ℂ)) := by
    filter_upwards [hac.ae_eq (Lp.coeFn_smul c ((evalDensity_memLp hz).toLp _)),
      hac.ae_eq (evalDensity_memLp hz).coeFn_toLp] with τ hsmul hτ
    unfold hardyEvalVector
    change (c • (evalDensity_memLp hz).toLp _) τ * _ = _
    rw [hsmul, Pi.smul_apply, hτ, smul_eq_mul, mul_assoc]
    congr 1
    unfold evalDensity
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    change conj z * (τ : ℂ) + s * τ = (s + conj z) * τ
    ring
  have hcsq : c * c = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    unfold c
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  unfold hardyEval
  change c * _ = _
  rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc, hcsq, div_eq_mul_inv, mul_comm]

end LiLiuPositiveRank

import LiLiuMirrorNorm

namespace LiLiuPositiveRank

open MeasureTheory Filter
open scoped Topology

noncomputable def hardyDensity (N : ℕ) (τ : ℝ) : ℝ :=
  Real.exp (2 * (1 / Real.log N) * τ) + Real.exp (2 * (1/8 : ℝ) * τ)

noncomputable def hardyMeasure (N : ℕ) : Measure ℝ :=
  volume.withDensity (fun τ => ENNReal.ofReal (hardyDensity N τ))

noncomputable def physicalCoord (N : ℕ) (τ : ℝ) : ℝ := Real.exp (-τ) / N

noncomputable def mirrorTimeValue (N r : ℕ) (a : Fin (2*r) → ℝ) (τ : ℝ) : ℝ :=
  let u := physicalCoord N τ
  Real.sqrt u * (mirrorTest r a u / 2 - u * deriv (mirrorTest r a) u) /
    (Real.sqrt (2 * Real.pi) * hardyDensity N τ)

theorem hardyDensity_pos (N : ℕ) (τ : ℝ) : 0 < hardyDensity N τ := by
  unfold hardyDensity
  positivity

theorem hardyDensity_continuous (N : ℕ) : Continuous (hardyDensity N) := by
  unfold hardyDensity
  fun_prop

theorem mirrorTimeValue_continuous (N r : ℕ) (a : Fin (2*r) → ℝ) :
    Continuous (mirrorTimeValue N r a) := by
  have hcoord : Continuous (physicalCoord N) := by unfold physicalCoord; fun_prop
  have hs := mirrorTest_smooth a
  have hder := hs.continuous_deriv (by simp)
  have hval := hs.continuous.comp hcoord
  have hd := hder.comp hcoord
  have hn : ∀ τ : ℝ, Real.sqrt (2 * Real.pi) * hardyDensity N τ ≠ 0 :=
    fun τ => mul_ne_zero (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne'
      (hardyDensity_pos N τ).ne'
  unfold mirrorTimeValue
  exact ((Real.continuous_sqrt.comp hcoord).mul
    ((hval.div_const _).sub (hcoord.mul hd))).div
    (continuous_const.mul (hardyDensity_continuous N)) hn

private theorem mirrorTimeValue_compact {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (a : Fin (2*r) → ℝ) : HasCompactSupport (fun τ => (mirrorTimeValue N r a τ : ℂ)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let L := -Real.log ((5/8 : ℝ)*N)
  let U := -Real.log ((3/8 : ℝ)*N)
  apply HasCompactSupport.intro (isCompact_Icc (a := L) (b := U))
  intro τ hout
  have hu : physicalCoord N τ ∉ Set.Icc (3/8 : ℝ) (5/8) := by
    intro hu
    have hl := (le_div_iff₀ hn).mp hu.1
    have hh := (div_le_iff₀ hn).mp hu.2
    have h₁ := Real.log_le_log (by positivity : 0 < (3/8 : ℝ)*N) hl
    have h₂ := Real.log_le_log (Real.exp_pos (-τ)) hh
    rw [Real.log_exp] at h₁ h₂
    exact hout ⟨by dsimp [L]; linarith, by dsimp [U]; linarith⟩
  simp [mirrorTimeValue, mirrorTest_eq_zero_of_outside hr a hu, mirrorTest_deriv_off hr a hu]

private theorem mirrorTimeValue_memLp {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (a : Fin (2*r) → ℝ) :
    MemLp (fun τ => (mirrorTimeValue N r a τ : ℂ)) 2 (hardyMeasure N) := by
  let : IsLocallyFiniteMeasure (hardyMeasure N) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (hardyDensity_continuous N)
  exact (Complex.continuous_ofReal.comp (mirrorTimeValue_continuous N r a)).memLp_of_hasCompactSupport
    (mirrorTimeValue_compact hN hr a)

private theorem mirrorTimeValue_add {N r : ℕ} (a b : Fin (2*r) → ℝ) (τ : ℝ) :
    mirrorTimeValue N r (a + b) τ = mirrorTimeValue N r a τ + mirrorTimeValue N r b τ := by
  have hadd : mirrorTest r (a+b) = mirrorTest r a + mirrorTest r b := by
    funext u
    simp [mirrorTest, add_mul, Finset.sum_add_distrib]
  have hda := (mirrorTest_smooth a).differentiable (by simp)
  have hdb := (mirrorTest_smooth b).differentiable (by simp)
  simp only [mirrorTimeValue, hadd, deriv_add hda.differentiableAt hdb.differentiableAt, Pi.add_apply]
  ring

private theorem mirrorTimeValue_smul {N r : ℕ} (c : ℝ) (a : Fin (2*r) → ℝ) (τ : ℝ) :
    mirrorTimeValue N r (c • a) τ = c * mirrorTimeValue N r a τ := by
  have hsmul : mirrorTest r (c • a) = fun u => c * mirrorTest r a u := by
    funext u
    simp [mirrorTest, Finset.mul_sum, mul_assoc]
  have hda := (mirrorTest_smooth a).differentiable (by simp)
  simp only [mirrorTimeValue, hsmul, deriv_const_mul c hda.differentiableAt]
  ring

noncomputable def hardyVectorMap (N r : ℕ) (hN : 0 < N) (hr : 0 < r) :
    (Fin (2*r) → ℝ) →ₗ[ℝ] Lp ℂ 2 (hardyMeasure N) where
  toFun a := (mirrorTimeValue_memLp hN hr a).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(mirrorTimeValue_memLp hN hr (a+b)).coeFn_toLp,
      Lp.coeFn_add ((mirrorTimeValue_memLp hN hr a).toLp _) ((mirrorTimeValue_memLp hN hr b).toLp _),
      (mirrorTimeValue_memLp hN hr a).coeFn_toLp, (mirrorTimeValue_memLp hN hr b).coeFn_toLp]
      with τ hab hright ha hb
    rw [hab, hright, Pi.add_apply, ha, hb, mirrorTimeValue_add, Complex.ofReal_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(mirrorTimeValue_memLp hN hr (c • a)).coeFn_toLp,
      Lp.coeFn_smul c ((mirrorTimeValue_memLp hN hr a).toLp _),
      (mirrorTimeValue_memLp hN hr a).coeFn_toLp] with τ hca hright ha
    rw [RingHom.id_apply, hca, hright, Pi.smul_apply, ha, mirrorTimeValue_smul,
      Complex.ofReal_mul, Complex.real_smul]

theorem hardyVectorMap_ae (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (a : Fin (2*r) → ℝ) :
    ⇑(hardyVectorMap N r hN hr a) =ᵐ[hardyMeasure N] fun τ => (mirrorTimeValue N r a τ : ℂ) :=
  (mirrorTimeValue_memLp hN hr a).coeFn_toLp

theorem hardyVectorMap_norm_sq (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (a : Fin (2*r) → ℝ) :
    ‖hardyVectorMap N r hN hr a‖ ^ 2 =
      ∫ τ : ℝ, hardyDensity N τ * (mirrorTimeValue N r a τ)^2 := by
  let v := hardyVectorMap N r hN hr a
  have hinner : inner ℂ v v = ((∫ τ, (mirrorTimeValue N r a τ)^2 ∂hardyMeasure N) : ℝ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hardyVectorMap_ae N r hN hr a] with τ hτ
    change inner ℂ (v τ) (v τ) = _
    change v τ = _ at hτ
    rw [hτ, inner_self_eq_norm_sq_to_K, Complex.norm_real, Real.norm_eq_abs]
    change ((|mirrorTimeValue N r a τ| : ℝ) : ℂ)^2 =
      ((mirrorTimeValue N r a τ ^ 2 : ℝ) : ℂ)
    exact_mod_cast sq_abs (mirrorTimeValue N r a τ)
  have heq : ‖v‖^2 = ∫ τ, (mirrorTimeValue N r a τ)^2 ∂hardyMeasure N := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
    rfl
  change ‖v‖ ^ 2 = _
  rw [heq]
  unfold hardyMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((hardyDensity_continuous N).measurable.ennreal_ofReal)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hardyDensity_pos _ _).le, smul_eq_mul]

end LiLiuPositiveRank

import Mathlib

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction NNReal ENNReal

noncomputable section

namespace LiLiuRemoteMoments

private abbrev X := Set.Icc (0 : ℝ) 1

private theorem cut_mass {ι : Type*} {l : Filter ι} {μs : ι → FiniteMeasure X}
    {μ : FiniteMeasure X} (h : Tendsto μs l (𝓝 μ)) {E : Set X}
    (hb : (μ : Measure X) (frontier E) = 0) :
    Tendsto (fun i => μs i E) l (𝓝 (μ E)) := by
  rcases eq_or_ne μ 0 with rfl | hn
  · have hm : Tendsto (fun i => (μs i).mass) l (𝓝 0) := by simpa using h.mass
    simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun i => bot_le (a := μs i E)) (fun i => (μs i).apply_le_mass E)
  · have h₀ : μ (frontier E) = 0 := (μ.null_iff_toMeasure_null _).mpr hb
    have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto h hn
    have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hnorm
      (E := E) (by rw [μ.normalize_eq_of_ne_zero hn, h₀, mul_zero])
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using h.mass.mul he

private def weighted (f : C(X, ℝ)) (μ : FiniteMeasure X) : FiniteMeasure X := by
  let ν := (μ : Measure X).withDensity fun x => ENNReal.ofReal (f x)
  letI : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal f.continuous
  exact ⟨ν, inferInstance⟩

private theorem integral_weighted (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x)
    (g : X →ᵇ ℝ) (μ : FiniteMeasure X) :
    ∫ x, g x ∂(weighted f μ : Measure X) = ∫ x, (f x * g x) ∂(μ : Measure X) := by
  change ∫ x, g x ∂((μ : Measure X).withDensity fun x => ENNReal.ofReal (f x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (hf _), smul_eq_mul]

theorem setIntegral_tendsto_nonneg {ι : Type*} {l : Filter ι} {μs : ι → FiniteMeasure X}
    {μ : FiniteMeasure X} (h : Tendsto μs l (𝓝 μ)) {E : Set X} (hE : MeasurableSet E)
    (hb : (μ : Measure X) (frontier E) = 0) (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun i => ∫ x in E, f x ∂(μs i : Measure X)) l (𝓝 (∫ x in E, f x ∂(μ : Measure X))) := by
  have hw : Tendsto (fun i => weighted f (μs i)) l (𝓝 (weighted f μ)) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    simp only [integral_weighted _ hf]
    exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h
      ((BoundedContinuousFunction.mkOfCompact f) * g)
  have hbw : (weighted f μ : Measure X) (frontier E) = 0 :=
    withDensity_absolutelyContinuous _ _ hb
  have eval (ν : FiniteMeasure X) :
      ((weighted f ν E : ℝ≥0) : ℝ) = ∫ x in E, f x ∂(ν : Measure X) := by
    change ((ν : Measure X).withDensity (fun x => ENNReal.ofReal (f x)) E).toReal = _
    rw [withDensity_apply _ hE, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hf) f.continuous.measurable.aestronglyMeasurable]
  have t : Tendsto (fun i => (((weighted f (μs i)) E : ℝ≥0) : ℝ)) l
      (𝓝 (((weighted f μ) E : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp (cut_mass hw hbw)
  simpa only [eval] using t

theorem setIntegral_tendsto_real {ι : Type*} {l : Filter ι} {μs : ι → FiniteMeasure X}
    {μ : FiniteMeasure X} (h : Tendsto μs l (𝓝 μ)) {E : Set X} (hE : MeasurableSet E)
    (hb : (μ : Measure X) (frontier E) = 0) (f : C(X, ℝ)) :
    Tendsto (fun i => ∫ x in E, f x ∂(μs i : Measure X)) l (𝓝 (∫ x in E, f x ∂(μ : Measure X))) := by
  let c := ContinuousMap.const X ‖f‖
  have h₁ := setIntegral_tendsto_nonneg h hE hb (f+c)
    (fun x => by change 0 ≤ f x + ‖f‖; linarith [f.neg_norm_le_apply x])
  have h₂ := setIntegral_tendsto_nonneg h hE hb c (fun _ => by exact norm_nonneg f)
  have hid (ν : FiniteMeasure X) : (∫ x in E, (f+c) x ∂(ν : Measure X)) -
      (∫ x in E, c x ∂(ν : Measure X)) = ∫ x in E, f x ∂(ν : Measure X) := by
    have hi : Integrable (fun x => f x) ((ν : Measure X).restrict E) :=
      (BoundedContinuousFunction.mkOfCompact f).integrable _
    simp only [ContinuousMap.add_apply, c, ContinuousMap.const_apply, integral_add hi (integrable_const _), add_sub_cancel_right]
  simpa only [hid] using h₁.sub h₂

theorem setIntegral_tendsto_complex {ι : Type*} {l : Filter ι} {μs : ι → FiniteMeasure X}
    {μ : FiniteMeasure X} (h : Tendsto μs l (𝓝 μ)) {E : Set X} (hE : MeasurableSet E)
    (hb : (μ : Measure X) (frontier E) = 0) (f : C(X, ℂ)) :
    Tendsto (fun i => ∫ x in E, f x ∂(μs i : Measure X)) l (𝓝 (∫ x in E, f x ∂(μ : Measure X))) := by
  let fr : C(X, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fi : C(X, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hr := (setIntegral_tendsto_real h hE hb fr).ofReal
  have hi := (setIntegral_tendsto_real h hE hb fi).ofReal.mul_const Complex.I
  have hid (ν : FiniteMeasure X) : ((∫ x in E, fr x ∂(ν : Measure X) : ℝ) : ℂ) +
      ((∫ x in E, fi x ∂(ν : Measure X) : ℝ) : ℂ) * Complex.I = ∫ x in E, f x ∂(ν : Measure X) :=
    setIntegral_re_add_im (f := fun x => f x) ((BoundedContinuousFunction.mkOfCompact f).integrable _)
  simpa only [hid] using hr.add hi

end LiLiuRemoteMoments

#print axioms LiLiuRemoteMoments.setIntegral_tendsto_real
#print axioms LiLiuRemoteMoments.setIntegral_tendsto_complex

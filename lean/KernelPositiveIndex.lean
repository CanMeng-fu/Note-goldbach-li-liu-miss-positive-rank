import HardyBridge
import LiLiuComplexCompression
import LiLiuMirrorPolarization

open MeasureTheory LiLiuPositiveRank

namespace LiLiuKernelIndex

noncomputable def sectionSpan (N : ℕ) : Submodule ℂ (Lp ℂ 2 (hardyMeasure N)) :=
  Submodule.span ℂ (Set.range fun z : {s : ℂ // StripPoint N s} => hardyEvalVector z.2)

theorem sectionSpan_dense {N : ℕ}
    (ha : ConditionalGoldbach.alpha N < ConditionalGoldbach.beta) :
    Dense (sectionSpan N : Set (Lp ℂ 2 (hardyMeasure N))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  apply ConditionalGoldbach.fourierLaplace_injective_strip ha
  intro s hs
  have hmem : hardyEvalVector hs ∈ sectionSpan N :=
    Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
  change hardyEval N x s = hardyEval N 0 s
  rw [hardyEval_eq_inner hs, hardyEval_eq_inner hs, inner_zero_right]
  exact hx _ hmem

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def comb {k : ℕ} (v : Fin k → E) (x : Fin k → ℂ) : E :=
  ∑ j, x j • v j

/-- Positivity on a finite-dimensional sphere survives simultaneous approximation
of all testing vectors in any prescribed dense subspace. -/
theorem approximate_positive_tests_in_set {k : ℕ} (T : E →L[ℂ] E) (t : ℝ)
    (S : Set E) (hS : Dense S) (v : Fin k → E)
    (hv : ∀ x : Fin k → ℂ, ‖x‖ = 1 →
      t * ‖comb v x‖^2 < (inner ℂ (comb v x) (T (comb v x))).re) :
    ∃ w : Fin k → E, (∀ i, w i ∈ S) ∧ ∀ x : Fin k → ℂ, ‖x‖ = 1 →
      t * ‖comb w x‖^2 < (inner ℂ (comb w x) (T (comb w x))).re := by
  let G := fun p : (Fin k → E) × (Fin k → ℂ) => comb p.1 p.2
  have hg : Continuous G := by unfold G comb; fun_prop
  let U : Set ((Fin k → E) × (Fin k → ℂ)) := {p |
    t * ‖G p‖^2 < (inner ℂ (G p) (T (G p))).re}
  have ho : IsOpen U := isOpen_lt (continuous_const.mul (hg.norm.pow 2))
    (Complex.continuous_re.comp (hg.inner (T.continuous.comp hg)))
  let B := Metric.sphere (0 : Fin k → ℂ) 1
  have hb : IsCompact B := isCompact_sphere _ _
  have hsub : ({v} : Set _) ×ˢ B ⊆ U := by
    rintro ⟨w, x⟩ ⟨hw, hx⟩
    have he : w = v := hw
    subst w
    exact hv x (by simpa [B, Metric.mem_sphere, dist_zero_right] using hx)
  obtain ⟨W, V, hW, _, hvW, hV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton hb ho hsub
  have hd := dense_pi (Set.univ : Set (Fin k)) (s := fun _ => (S : Set E)) (fun _ _ => hS)
  obtain ⟨w, hS', hw⟩ := hd.exists_mem_open hW ⟨v, hvW (Set.mem_singleton v)⟩
  refine ⟨w, fun i => hS' i (Set.mem_univ _), ?_⟩
  intro x hx
  have hB : x ∈ B := by simpa [B, Metric.mem_sphere, dist_zero_right] using hx
  exact hWV (show (w, x) ∈ W ×ˢ V from ⟨hw, hV hB⟩)

theorem approximate_positive_tests {k : ℕ} (T : E →L[ℂ] E) (t : ℝ)
    (S : Submodule ℂ E) (hS : Dense (S : Set E)) (v : Fin k → E)
    (hv : ∀ x : Fin k → ℂ, ‖x‖ = 1 →
      t * ‖comb v x‖^2 < (inner ℂ (comb v x) (T (comb v x))).re) :
    ∃ w : Fin k → E, (∀ i, w i ∈ S) ∧ ∀ x : Fin k → ℂ, ‖x‖ = 1 →
      t * ‖comb w x‖^2 < (inner ℂ (comb w x) (T (comb w x))).re :=
  approximate_positive_tests_in_set T t S hS v hv

theorem positive_on_eigenfamily {k : ℕ} (T : E →L[ℂ] E)
    (v : Fin k → E) (μ : Fin k → ℝ) (hv : Orthonormal ℂ v)
    (he : ∀ i, T (v i) = (μ i : ℂ) • v i) {t : ℝ} (hi : ∀ i, t < μ i)
    (x : Fin k → ℂ) (hx : ‖x‖ = 1) :
    t * ‖comb v x‖^2 < (inner ℂ (comb v x) (T (comb v x))).re := by
  have hT : T (comb v x) = comb v (fun i => x i * (μ i : ℂ)) := by
    simp only [comb, map_sum, map_smul, he, smul_smul]
  have hr (z : ℂ) : ((starRingEnd ℂ) z * z).re = ‖z‖^2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hr' (z : ℂ) (a : ℝ) : ((starRingEnd ℂ) z * (z * (a : ℂ))).re = ‖z‖^2 * a := by
    rw [← mul_assoc, Complex.mul_re, hr]
    simp
  rw [hT, norm_sq_eq_re_inner (𝕜 := ℂ)]
  unfold comb
  rw [hv.inner_sum x x Finset.univ, hv.inner_sum x _ Finset.univ]
  change t * (∑ i, (starRingEnd ℂ) (x i) * x i).re <
    (∑ i, (starRingEnd ℂ) (x i) * (x i * (μ i : ℂ))).re
  simp only [Complex.re_sum, hr, hr', Finset.mul_sum]
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! hz
    have hzero : x = 0 := funext hz
    simp [hzero] at hx
  apply Finset.sum_lt_sum
  · intro i _
    simpa only [mul_comm t] using mul_le_mul_of_nonneg_left (hi i).le (sq_nonneg ‖x i‖)
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    simpa only [mul_comm t] using mul_lt_mul_of_pos_left (hi j)
      (sq_pos_of_pos (norm_pos_iff.mpr hj))

end Approximation

/-- Exact positive-index characterization using only finite linear combinations
of strip evaluation vectors. The coefficient sphere uses its sup norm. -/
theorem rank_iff_finite_sections {N k : ℕ}
    (ha : ConditionalGoldbach.alpha N < ConditionalGoldbach.beta)
    (basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (hardyMeasure N))) (μ : ℕ → ℝ)
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N))
    (he : ∀ j, T (basis j) = (μ j : ℂ) • basis j)
    (hs : Summable (fun j => μ j ^ 2)) {t : ℝ} (ht : 0 < t) :
    (∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i)) ↔
    ∃ w : Fin k → Lp ℂ 2 (hardyMeasure N),
      (∀ i, w i ∈ sectionSpan N) ∧ ∀ x : Fin k → ℂ, ‖x‖ = 1 →
      t * ‖∑ i, x i • w i‖^2 <
        (inner ℂ (∑ i, x i • w i) (T (∑ i, x i • w i))).re := by
  constructor
  · rintro ⟨ix, hinj, hi⟩
    exact approximate_positive_tests T t _ (sectionSpan_dense ha) (fun i => basis (ix i))
      (positive_on_eigenfamily T _ _ (basis.orthonormal.comp ix hinj) (fun i => he (ix i)) hi)
  · rintro ⟨w, _, h⟩
    let J : (Fin k → ℂ) →ₗ[ℂ] Lp ℂ 2 (hardyMeasure N) :=
      ∑ i, (LinearMap.proj i).smulRight (w i)
    have hJ (x : Fin k → ℂ) : J x = ∑ i, x i • w i := by simp [J, LinearMap.sum_apply]
    apply rank_of_complex_test basis μ T he hs J ht
    intro x hx
    let c : ℝ := ‖x‖⁻¹
    have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
    have hn : ‖c • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
    have hp := h (c • x) hn
    rw [← hJ] at hp
    have hj : J (c • x) = c • J x := (J.restrictScalars ℝ).map_smul c x
    rw [hj, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, real_smul_operator_form] at hp
    by_contra! hle
    have hbad := mul_le_mul_of_nonneg_left hle (sq_nonneg c)
    linarith only [hp, hbad]

abbrev Point (N : ℕ) := {s : ℂ // StripPoint N s}

noncomputable def sectionMap (N : ℕ) : (Point N →₀ ℂ) →ₗ[ℂ] Lp ℂ 2 (hardyMeasure N) :=
  Finsupp.linearCombination ℂ fun z => hardyEvalVector z.2

noncomputable def moment {N : ℕ} (K : ℂ → ℂ → ℂ) (c : Point N →₀ ℂ) : ℂ :=
  ∑ i ∈ c.support, ∑ j ∈ c.support, star (c i) * (c j * K i.val j.val)

private theorem sectionMap_moment {N : ℕ}
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N))
    (K : ℂ → ℂ → ℂ)
    (hK : ∀ i j : Point N, inner ℂ (hardyEvalVector i.2) (T (hardyEvalVector j.2)) = K i.1 j.1)
    (c : Point N →₀ ℂ) :
    inner ℂ (sectionMap N c) (T (sectionMap N c)) = moment K c := by
  unfold sectionMap moment
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, hK, starRingEnd_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A certificate for the full positive index expressed entirely in frozen kernel
values and explicit Gram integrals. The union of the k finite supports is finite. -/
def FinitePositiveCertificate (N k : ℕ) [NeZero N] (t : ℝ) : Prop :=
  ∃ f : Fin k → (Point N →₀ ℂ), ∀ x : Fin k → ℂ, ‖x‖ = 1 →
    let c := ∑ i, x i • f i
    t * (moment (evaluationGram N) c).re < (moment (frozenHardyKernel N) c).re

theorem rank_iff_kernel_certificate {N k : ℕ} [NeZero N] (hN : 1 < N) (hG : frozenLocalGRH N)
    (ha : ConditionalGoldbach.alpha N < ConditionalGoldbach.beta)
    (basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (hardyMeasure N))) (μ : ℕ → ℝ)
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N)) (hT : frozenRealizes N T)
    (he : ∀ j, T (basis j) = (μ j : ℂ) • basis j) (hs : Summable (fun j => μ j ^ 2))
    {t : ℝ} (ht : 0 < t) :
    (∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i)) ↔
    FinitePositiveCertificate N k t := by
  rw [rank_iff_finite_sections ha basis μ T he hs ht]
  have hK (i j : Point N) : inner ℂ (hardyEvalVector i.2) (T (hardyEvalVector j.2)) =
      frozenHardyKernel N i.1 j.1 := (hardyEval_eq_inner i.2 _).symm.trans
    ((frozenRealizes_iff_kernel_action hN hG T).mp hT _ _ i.2 j.2)
  have hGram (i j : Point N) :
      inner ℂ (hardyEvalVector i.2) ((ContinuousLinearMap.id ℂ _) (hardyEvalVector j.2)) =
        evaluationGram N i.1 j.1 := (hardyEval_eq_inner i.2 _).symm.trans (hardyEval_of_evalVector i.2 j.2)
  have hform (f : Fin k → (Point N →₀ ℂ)) (x : Fin k → ℂ) :
      let c := ∑ i, x i • f i
      let v := ∑ i, x i • sectionMap N (f i)
      (t * ‖v‖^2 < (inner ℂ v (T v)).re) ↔
        t * (moment (evaluationGram N) c).re < (moment (frozenHardyKernel N) c).re := by
    dsimp only
    have heq : sectionMap N (∑ i, x i • f i) = ∑ i, x i • sectionMap N (f i) := by
      simp only [map_sum, map_smul]
    rw [← heq, norm_sq_eq_re_inner (𝕜 := ℂ), ← sectionMap_moment _ _ hK,
      ← sectionMap_moment _ _ hGram]
    rfl
  have hmem (v) : v ∈ sectionSpan N ↔ ∃ c, sectionMap N c = v :=
    Finsupp.mem_span_range_iff_exists_finsupp
  constructor
  · rintro ⟨w, hw, h⟩
    choose f hf using fun i => (hmem _).mp (hw i)
    exact ⟨f, fun x hx => (hform f x).mp (by simpa only [hf] using h x hx)⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, fun i => (hmem _).mpr ⟨f i, rfl⟩, fun x hx => (hform f x).mpr (hf x hx)⟩

end LiLiuKernelIndex

#print axioms LiLiuKernelIndex.rank_iff_finite_sections
#print axioms LiLiuKernelIndex.rank_iff_kernel_certificate

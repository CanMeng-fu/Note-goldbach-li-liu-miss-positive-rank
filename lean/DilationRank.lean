import FuDilatedDiscrepancy
import HardyBridge
import LiLiuPositiveRank

namespace LiLiuDilationBridge

open ConditionalGoldbach GoldbachSpectral435 LiLiuPositiveRank MeasureTheory
open GoldbachSpectral435.FiniteDiscrepancy
open Complex

theorem vector_add {N M : ℕ} (hm : 0 < M)
    {f g h : ℝ → ℝ} (F : FiniteModelWeight f) (G : FiniteModelWeight g) (H : FiniteModelWeight h)
    (e : h = f+g) (hab : (1/9 : ℝ) ∈ Set.Ioo (alpha N) beta) :
    testVector N M hm h H = testVector N M hm f F + testVector N M hm g G := by
  subst h
  exact testVector_add N M hm f g F G H _ (by norm_num) hab

-- The comparison of the Mellin pairings follows @RaymondVoldemortFu's fixed-scale test combination.
theorem vector_smul (N M : ℕ) (mp : 0<M)
    (hab : (1/9 : ℝ) ∈ Set.Ioo (alpha N) beta) (r : ℝ) (f h : ℝ → ℝ)
    (hf : FiniteModelWeight f) (hh : FiniteModelWeight h)
    (e : h = fun t => r*f t) :
    testVector N M mp h hh = (r : ℂ) • testVector N M mp f hf := by
  subst h
  let g := fun t => r*f t
  let σ : ℝ := 1/9
  have sp : 0<σ := by norm_num [σ]
  have comp (t : ℝ) : companion g t=r*companion f t := by unfold companion g; ring
  have mell (s : ℂ) : mellinWeight g s=(r:ℂ)*mellinWeight f s := by
    unfold mellinWeight
    simp_rw [comp,Complex.ofReal_mul]
    exact mellin_const_smul (fun t : ℝ => (companion f t:ℂ)) s (r:ℂ)
  apply ext_inner_right ℂ
  intro v
  change paperInner v (testVector N M mp g _) = inner ℂ ((r:ℂ) • testVector N M mp f hf) v
  rw [inner_smul_left,Complex.conj_ofReal]
  change paperInner v (testVector N M mp g _)=(r:ℂ)*paperInner v (testVector N M mp f hf)
  rw [← testVector_rep N M mp g _ σ sp hab v,← testVector_rep N M mp f hf σ sp hab v]
  unfold finiteFunctionalValue verticalMellin
  change _*(∫ t : ℝ, (M:ℂ)^line σ t*mellinWeight g (line σ t)*(1+line σ t)*fourierLaplace v (line σ t))=_
  have point (s : ℂ) : (M:ℂ)^s*mellinWeight g s*(1+s)*fourierLaplace v s=
      (r:ℂ)*((M:ℂ)^s*mellinWeight f s*(1+s)*fourierLaplace v s) := by rw [mell]; ring
  simp_rw [point]
  rw [integral_const_mul]
  change _*((r:ℂ)*(∫ t : ℝ, _))=(r:ℂ)*(_*(∫ t : ℝ, _))
  rw [mul_left_comm]
  rfl

/-- The test vector of a real linear family is linear in its parameters. -/
noncomputable def testFamily {N M : ℕ} {ι : Type*} (hm : 0 < M)
    (hab : (1/9 : ℝ) ∈ Set.Ioo (alpha N) beta)
    (F : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (W : ∀ x, FiniteModelWeight (F x)) :
    (ι → ℝ) →ₗ[ℝ] HardySpace (alpha N) beta where
  toFun x := testVector N M hm (F x) (W x)
  map_add' x y := vector_add hm (W x) (W y) (W (x+y)) (map_add F x y) hab
  map_smul' c x := (vector_smul N M hm hab c (F x) (F (c • x)) (W x) (W (c • x))
    (map_smul F c x)).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) c _).symm

/-- An arbitrary integral dilation and an arbitrary finite real family of
compact weights. The criterion uses two finite sums and a scalar norm integral. -/
theorem rank_of_dilated_discrepancy {N k d : ℕ} [NeZero N] (hd : 0 < d)
    (he : Even N) (hl : Real.exp 10 < (N : ℝ)) (hg : frozenLocalGRH N)
    (F : (Fin (2*k) → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (W : ∀ x, FiniteModelWeight (F x))
    {t : ℝ} (ht : 0 < t)
    (hdisc : ∀ x, (∑ i, x i^2) = 1 →
      t * normFunctional (d*N) (F x) (alpha N) <
        (arithmetic N (d*N) (F x) - continuousModel N d (F x)).re) :
    let H := Lp ℂ 2 (LiLiuPositiveRank.hardyMeasure N)
    ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
      frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
      Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j : ℂ) • basis j) ∧
      ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  obtain ⟨hlarge, _, ha⟩ := large_parameters hl
  let T := residualOperator ha N
  let M := d*N
  have hm : 0 < M := Nat.mul_pos hd (NeZero.pos N)
  have hlog := (Real.lt_log_iff_exp_lt (by exact_mod_cast NeZero.pos N : 0 < (N : ℝ))).mpr hl
  have hab : (1/9 : ℝ) ∈ Set.Ioo (alpha N) beta := by
    constructor
    · exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    · norm_num [beta]
  let J := testFamily hm hab F W
  obtain ⟨_,_,hc,hsa,_,⟨sp⟩,_⟩ := proposition_5_3 N he hl hg ha
  refine ⟨sp.basis, sp.values, T, ?_, hc, hsa, sp.squareSummable, sp.diagonal, ?_⟩
  · exact LiLiuHardyBridge.realizes_of_upstream_pairing N (by omega) hg T
      (proposition_5_4_kernel_pairing N he hl hg ha)
  · apply rank_from_positive_tests sp.basis sp.values T sp.diagonal sp.squareSummable J ht
    intro x hx
    obtain ⟨hn,hq⟩ := exact_form N d hd he hl hg ha (F x) (W x)
    change ‖J x‖^2 = _ at hn
    change inner ℂ (J x) (T (J x)) = _ at hq
    exact lt_of_eq_of_lt (congrArg (t * ·) hn)
      (lt_of_lt_of_eq (hdisc x hx) (congrArg Complex.re hq).symm)

end LiLiuDilationBridge

#print axioms LiLiuDilationBridge.rank_of_dilated_discrepancy

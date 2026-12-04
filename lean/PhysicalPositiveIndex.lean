import DilatedResidueRank
import CommonPhysicalFamily
import RealInertia
import FrozenUniqueness

noncomputable section

namespace LiLiuDilationBridge

open ConditionalGoldbach GoldbachSpectral435 LiLiuPositiveRank LiLiuKernelIndex
open PhysicalTests LiLiuCommonPhysicalFamily FiniteDiscrepancy MeasureTheory

private def coordRe {k : ℕ} (i : Fin k) : (Fin k → ℂ) →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (LinearMap.proj i)

private def coordIm {k : ℕ} (i : Fin k) : (Fin k → ℂ) →ₗ[ℝ] ℝ :=
  Complex.imLm.comp (LinearMap.proj i)

private def realCoords (k : ℕ) : (Fin k → ℂ) →ₗ[ℝ] (Fin k ⊕ Fin k → ℝ) :=
  LinearMap.pi (Sum.elim coordRe (fun i => -coordIm i))

private def imagCoords (k : ℕ) : (Fin k → ℂ) →ₗ[ℝ] (Fin k ⊕ Fin k → ℝ) :=
  LinearMap.pi (Sum.elim coordIm coordRe)

private theorem split_term {E : Type*} [AddCommGroup E] [Module ℂ E]
    (z : ℂ) (u v : E) :
    z • (u + Complex.I • v) =
      ((z.re : ℂ) • u + (-(z.im : ℂ)) • v) +
      Complex.I • ((z.im : ℂ) • u + (z.re : ℂ) • v) := by
  have h₁ : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    simpa only [mul_comm Complex.I] using Complex.re_add_im z
  have h₂ : -(z.im : ℂ) + Complex.I * (z.re : ℂ) = z * Complex.I := by
    apply Complex.ext <;> simp
  simp only [smul_add, smul_smul]
  calc
    _ = ((z.re:ℂ) + Complex.I * (z.im:ℂ)) • u +
        (-(z.im:ℂ) + Complex.I * (z.re:ℂ)) • v := by rw [h₁, h₂]
    _ = _ := by simp only [add_smul]; abel

private theorem split_comb {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : Fin k → E) (J : (Fin k ⊕ Fin k → ℝ) → E)
    (hJ : ∀ a, J a = ∑ i, (a i : ℂ) • Sum.elim u v i)
    (z : Fin k → ℂ) :
    comb (fun i => u i + Complex.I • v i) z =
      J (realCoords k z) + Complex.I • J (imagCoords k z) := by
  rw [hJ, hJ, Fintype.sum_sum_type, Fintype.sum_sum_type]
  unfold comb
  simp_rw [split_term]
  simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_add,
    realCoords, imagCoords, coordRe, coordIm, LinearMap.pi_apply, Sum.elim_inl, Sum.elim_inr,
    LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.proj_apply, Complex.ofReal_neg,
    Complex.reLm_coe, Complex.imLm_coe]

private noncomputable def physicalQuadratic {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta) (t : ℝ)
    (J : E →ₗ[ℝ] HardySpace (alpha N) beta) : QuadraticForm ℝ E :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℝ (fun x y => shiftedForm T t (J x) (J y))
    (by intros; simp [shiftedForm, mul_add]; ring)
    (by intros; simp [shiftedForm, RCLike.real_smul_eq_coe_smul (K := ℂ),
          Complex.mul_re]; ring)
    (by intros; simp [shiftedForm, mul_add]; ring)
    (by intros; simp [shiftedForm, RCLike.real_smul_eq_coe_smul (K := ℂ),
          Complex.mul_re]; ring))

/-- A positive k-plane of the canonical residual operator yields k real
physical weights on a common integer scale satisfying the residue inequality. -/
theorem residue_family_of_positive_rank {N k : ℕ} [NeZero N] (he : Even N)
    (hl : Real.exp 10 < (N : ℝ)) (hg : frozenLocalGRH N) (ha : alpha N < beta)
    (b : HilbertBasis ℕ ℂ (HardySpace (alpha N) beta)) (μ : ℕ → ℝ)
    (heig : ∀ i, residualOperator ha N (b i) = (μ i : ℂ) • b i) {t : ℝ}
    (rank : ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i)) :
    ∃ (d : ℕ) (_ : 0 < d) (F : (Fin k → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (_ : ∀ x, FiniteModelWeight (F x)),
      ∀ x, (∑ i, x i^2) = 1 → 0 < residueExcess N d t (F x) := by
  classical
  obtain ⟨ix,hinj,hpos⟩ := rank
  let T := residualOperator ha N
  have dense := dense_complexification N hl
  obtain ⟨w,hw,h⟩ := approximate_positive_tests_in_set T t _ dense (fun i => b (ix i))
    (positive_on_eigenfamily T _ _ (b.orthonormal.comp ix hinj) (fun i => heig (ix i)) hpos)
  choose u hu v hv hw using hw
  let V := Sum.elim u v
  have test (i) : V i ∈ tests N := by cases i with
    | inl i => exact hu i
    | inr i => exact hv i
  obtain ⟨d,hd,F,W,rep⟩ := exists_common_family hl V test
  let M := d*N
  have hm : 0 < M := Nat.mul_pos hd (NeZero.pos N)
  let J := testFamily hm (sample_line hl) F W
  let Q := physicalQuadratic T t J
  have hQ (a) : Q a = shiftedForm T t (J a) (J a) := rfl
  have normR (a c) : (inner ℂ (J a) (J c)).im = 0 :=
    RCLike.conj_eq_iff_im.mp (inner_real N M hl hm (F a) (F c) (W a) (W c))
  have opR (a c) : (inner ℂ (J a) (T (J c))).im = 0 :=
    RCLike.conj_eq_iff_im.mp (residual_real N M hm he hl hg ha (F a) (F c) (W a) (W c))
  have hnorm (y : HardySpace (alpha N) beta) : ‖y‖^2 = (inner ℂ y y).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) y
  obtain ⟨L,_,hL⟩ := real_tests_of_positive_double Q (realCoords k) (imagCoords k) (by
    intro z hz
    have hp := h z hz
    have eq : comb w z = J (realCoords k z) + Complex.I • J (imagCoords k z) := by
      rw [show w = (fun i => u i + Complex.I • v i) from funext hw]
      exact split_comb u v J rep z
    rw [eq, hnorm, map_add, map_smul,
      split_real_inner _ _ _ _ (normR _ _) (normR _ _),
      split_real_inner _ _ _ _ (opR _ _) (opR _ _)] at hp
    simp only [hQ, shiftedForm]
    linarith only [hp])
  refine ⟨d,hd,F.comp L,fun x => W (L x),?_⟩
  intro x hx
  have nx : x ≠ 0 := by rintro rfl; simp at hx
  have p := hL x nx
  rw [hQ] at p
  obtain ⟨hn,hq⟩ := exact_form N d hd he hl hg ha (F (L x)) (W (L x))
  change ‖J (L x)‖^2 = _ at hn
  change inner ℂ (J (L x)) (T (J (L x))) = _ at hq
  unfold shiftedForm at p
  rw [← hnorm, hn, hq, Complex.sub_re,
    LiLiuResidueSquares.arithmetic_re_eq_residue_squares] at p
  change 0 < residueExcess N d t (F (L x))
  unfold residueExcess
  linarith only [p]

theorem frozen_iff_uniform_residue_excess : LiLiuFrozenReduction.Goal ↔ UniformResidueExcess := by
  refine ⟨?_, frozen_of_uniform_residue_excess⟩
  rintro ⟨_,_,N₀,full⟩
  refine ⟨N₀,?_⟩
  intro N instN hn he hl hg k hm
  obtain ⟨b,μ,⟨T,hT,_,_,_,heig⟩,rank⟩ := full N hn he hl hg hm
  obtain ⟨hlarge,_,ha⟩ := large_parameters hl
  have actual := LiLiuHardyBridge.realizes_of_upstream_pairing N (by omega) hg
    (residualOperator ha N) (proposition_5_4_kernel_pairing N he hl hg ha)
  have ident := LiLiuHardyBridge.frozen_operator_unique (by omega) hg ha hT actual
  exact residue_family_of_positive_rank he hl hg ha b μ (fun i => ident ▸ heig i) rank

/-- On a finite real family the signed residue excess is a quadratic form
on its coefficient space. -/
theorem exists_residue_quadratic {N d n : ℕ} [NeZero N] (hd : 0 < d) (he : Even N)
    (hl : Real.exp 10 < (N : ℝ)) (hg : frozenLocalGRH N)
    (F : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (W : ∀ x, FiniteModelWeight (F x)) (t : ℝ) :
    ∃ Q : QuadraticForm ℝ (Fin n → ℝ), ∀ x, Q x = residueExcess N d t (F x) := by
  obtain ⟨_, _, ha⟩ := large_parameters hl
  let T := residualOperator ha N
  let J := testFamily (Nat.mul_pos hd (NeZero.pos N)) (sample_line hl) F W
  refine ⟨physicalQuadratic T t J, ?_⟩
  intro x
  obtain ⟨hn, hq⟩ := exact_form N d hd he hl hg ha (F x) (W x)
  change ‖J x‖ ^ 2 = _ at hn
  change inner ℂ (J x) (T (J x)) = _ at hq
  have hnorm : ‖J x‖^2 = (inner ℂ (J x) (J x)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
  change shiftedForm T t (J x) (J x) = _
  rw [shiftedForm, ← hnorm, hn, hq, Complex.sub_re, LiLiuResidueSquares.arithmetic_re_eq_residue_squares]
  unfold residueExcess
  ring

end LiLiuDilationBridge

#print axioms LiLiuDilationBridge.residue_family_of_positive_rank
#print axioms LiLiuDilationBridge.frozen_iff_uniform_residue_excess

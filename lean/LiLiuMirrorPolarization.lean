import LiLiuActualMirrorRank

namespace LiLiuPositiveRank

open ArithmeticFunction Finset MeasureTheory

theorem mirrorTest_add_coeff {r : ℕ} (a b : Fin (2*r) → ℝ) (v : ℝ) :
    mirrorTest r (a+b) v = mirrorTest r a v + mirrorTest r b v := by
  simp [mirrorTest, add_mul, Finset.sum_add_distrib]

theorem mirrorTest_sub_coeff {r : ℕ} (a b : Fin (2*r) → ℝ) (v : ℝ) :
    mirrorTest r (a-b) v = mirrorTest r a v - mirrorTest r b v := by
  simp [mirrorTest, sub_mul, Finset.sum_sub_distrib]

theorem mirrorTest_smul_coeff {r : ℕ} (c : ℝ) (a : Fin (2*r) → ℝ) (v : ℝ) :
    mirrorTest r (c • a) v = c * mirrorTest r a v := by
  simp [mirrorTest, Finset.mul_sum, mul_assoc]

/-- Every nonzero nonnegative combination can be rescaled into the paper's
smooth bounded weight class. The scalar is positive and common to all points. -/
theorem mirrorTest_admissible_after_scaling {r : ℕ} (hr : 0 < r) (a : Fin (2*r) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hne : a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      let f := mirrorTest r (c • a)
      ContDiff ℝ (⊤ : ℕ∞) f ∧ Function.support f ⊆ Set.Icc (1/3) (2/3) ∧
      (∀ u, 0 ≤ f u ∧ f u ≤ 1) ∧ (∀ u, f u = f (1-u)) ∧ f ≠ 0 := by
  let f := mirrorTest r a
  have hnon (v : ℝ) : 0 ≤ f v := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (ha i)
    have hc (y : ℝ) : 0 ≤ mirrorCell r i y := by
      unfold mirrorCell mirrorProfile
      split_ifs <;> positivity
    exact div_nonneg (add_nonneg (hc _) (hc _)) (Real.sqrt_nonneg _)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (3/8 : ℝ)) (b := (5/8 : ℝ))).exists_bound_of_continuousOn
    (mirrorTest_smooth a).continuous.continuousOn
  let M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1/M, by positivity, mirrorTest_smooth _, ?_, ?_, ?_, ?_⟩
  · intro v hv
    by_contra ho
    have hj : v ∉ Set.Icc (3/8 : ℝ) (5/8) := by
      intro h
      exact ho ⟨by linarith [h.1], by linarith [h.2]⟩
    exact hv (mirrorTest_eq_zero_of_outside hr _ hj)
  · intro u
    rw [mirrorTest_smul_coeff]
    refine ⟨mul_nonneg (by positivity) (hnon u), ?_⟩
    have hb : f u ≤ M := by
      by_cases hh : u ∈ Set.Icc (3/8 : ℝ) (5/8)
      · exact (le_abs_self _).trans ((hB u hh).trans (le_max_left _ _))
      · exact (mirrorTest_eq_zero_of_outside hr a hh).le.trans hM.le
    calc
      (1/M)*f u ≤ (1/M)*M := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 1 := by field_simp
  · exact fun u => (mirrorTest_reflect _ u).symm
  · intro hzero
    have hf : (∑ i, ((1/M) * a i)^2) = 0 := by
      have hz := (mirrorTest_mass hr ((1/M) • a)).symm
      rw [hzero] at hz
      simpa [Pi.smul_apply, smul_eq_mul] using hz
    apply hne
    funext i
    have hi := Finset.single_le_sum (f := fun j => ((1/M) * a j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hf] at hi
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))).resolve_left
      (one_div_ne_zero hM.ne')

theorem mirrorPhysicalForm_reflected {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (σ : ℝ) (x : Fin (2*r) → ℝ) :
    mirrorPhysicalForm N r σ x = σ * (∑ i, x i^2) -
      (∑ m ∈ (Ico 1 N).filter (fun m => Nat.Coprime m N),
        vonMangoldt m * vonMangoldt (N-m) * mirrorTest r x ((m : ℝ)/N)^2) / N := by
  unfold mirrorPhysicalForm
  simp only [mirrorTest_reflect, ← sq, mirrorTest_mass hr]
  congr 2
  apply Finset.sum_congr rfl
  intro m hm
  have hmN := (mem_Ico.mp (mem_filter.mp hm).1).2.le
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have href : (((N-m : ℕ) : ℝ)/N) = 1 - (m : ℝ)/N := by
    rw [Nat.cast_sub hmN, sub_div, div_self hn]
  rw [href, mirrorTest_reflect]
  ring

theorem mirrorPhysicalForm_add_sub {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (σ : ℝ)
    (a b : Fin (2*r) → ℝ) :
    mirrorPhysicalForm N r σ (a-b) + mirrorPhysicalForm N r σ (a+b) =
      2 * mirrorPhysicalForm N r σ a + 2 * mirrorPhysicalForm N r σ b := by
  simp only [mirrorPhysicalForm_reflected hN hr, Pi.sub_apply, Pi.add_apply,
    mirrorTest_add_coeff, mirrorTest_sub_coeff]
  have hsum {ι : Type} (s : Finset ι) (w f g : ι → ℝ) :
      (∑ i ∈ s, w i * (f i - g i)^2) + (∑ i ∈ s, w i * (f i + g i)^2) =
      2 * (∑ i ∈ s, w i * (f i)^2) + 2 * (∑ i ∈ s, w i * (g i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have hmass := hsum Finset.univ (fun _ => 1) a b
  simp only [one_mul] at hmass
  have hcount := hsum ((Ico 1 N).filter (fun m => Nat.Coprime m N))
    (fun m => vonMangoldt m * vonMangoldt (N-m))
    (fun m => mirrorTest r a ((m : ℝ)/N)) (fun m => mirrorTest r b ((m : ℝ)/N))
  linear_combination σ * hmass - hcount / (N : ℝ)

theorem mirrorPhysicalForm_smul {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (σ c : ℝ)
    (a : Fin (2*r) → ℝ) : mirrorPhysicalForm N r σ (c • a) =
      c^2 * mirrorPhysicalForm N r σ a := by
  simp only [mirrorPhysicalForm_reflected hN hr, Pi.smul_apply, smul_eq_mul,
    mirrorTest_smul_coeff, mul_pow]
  simp_rw [show ∀ w v : ℝ, w * (c^2 * v^2) = c^2 * (w*v^2) from fun _ _ => by ring]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem real_smul_operator_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (T : E →L[ℂ] E) (c : ℝ) (v : E) :
    (inner ℂ (c • v) (T (c • v))).re = c^2 * (inner ℂ v (T v)).re := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c v, map_smul,
    inner_smul_left, inner_smul_right]
  change ((star (c : ℂ)) * ((c : ℂ) * inner ℂ v (T v))).re = _
  simp [Complex.mul_re]
  ring

/-- The physical identity for all nonnegative mirror combinations determines the
quadratic form for arbitrary real coefficients, using three nonnegative tests. -/
theorem hardyMirrorQuadratic_of_nonnegative {N k : ℕ} {σ : ℝ}
    (T : Lp ℂ 2 (hardyMeasure N) →L[ℂ] Lp ℂ 2 (hardyMeasure N))
    (h : ∀ (hN : 0 < N) (r : ℕ) (hr : 0 < r), r ≤ k → ∀ x, (∀ i, 0 ≤ x i) →
      let v := hardyVectorMap N r hN hr x
      (inner ℂ v (T v)).re = mirrorPhysicalForm N r σ x) : HardyMirrorQuadratic N k σ T := by
  intro hN r hr hrk x
  let a := fun i => max (x i) 0
  let b := fun i => max (-x i) 0
  have hab : a-b = x := by
    funext i
    dsimp [a,b]
    rcases le_total 0 (x i) with hh | hh
    · rw [max_eq_left hh, max_eq_right (neg_nonpos.mpr hh), sub_zero]
    · rw [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), zero_sub, neg_neg]
  have ha := h hN r hr hrk a (fun i => le_max_right _ _)
  have hb := h hN r hr hrk b (fun i => le_max_right _ _)
  have hp := h hN r hr hrk (a+b) (fun i => add_nonneg (le_max_right _ _) (le_max_right _ _))
  let J := hardyVectorMap N r hN hr
  have hpara : (inner ℂ (J (a-b)) (T (J (a-b)))).re + (inner ℂ (J (a+b)) (T (J (a+b)))).re =
      2 * (inner ℂ (J a) (T (J a))).re + 2 * (inner ℂ (J b) (T (J b))).re := by
    simp only [map_sub, map_add, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      Complex.add_re, Complex.sub_re]
    ring
  change (inner ℂ (J x) (T (J x))).re = _
  rw [← hab]
  change (inner ℂ (J a) (T (J a))).re = _ at ha
  change (inner ℂ (J b) (T (J b))).re = _ at hb
  change (inner ℂ (J (a+b)) (T (J (a+b)))).re = _ at hp
  rw [ha, hb, hp] at hpara
  linarith only [hpara, mirrorPhysicalForm_add_sub hN hr σ a b]

end LiLiuPositiveRank

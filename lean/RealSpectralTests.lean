import LiLiuComplexCompression

namespace LiLiuPositiveRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private theorem unit_test_to_strict {k : ℕ} (J : (Fin k → ℝ) →ₗ[ℝ] E)
    (T : E →L[ℂ] E) (t : ℝ)
    (hTest : ∀ x, (∑ i, x i ^ 2) = 1 →
      t * ‖J x‖ ^ 2 < (inner ℂ (J x) (T (J x))).re)
    (x : Fin k → ℝ) (hx : x ≠ 0) :
    t * (inner ℂ (J x) (J x)).re < (inner ℂ (J x) (T (J x))).re := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let S := ∑ i, x i ^ 2
  have hS : 0 < S := Finset.sum_pos' (fun i _ => sq_nonneg (x i))
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let c := (Real.sqrt S)⁻¹
  have hunit : (∑ i, (c • x) i ^ 2) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, c, inv_pow]
    change (Real.sqrt S ^ 2)⁻¹ * S = 1
    rw [Real.sq_sqrt hS.le, inv_mul_cancel₀ hS.ne']
  have h := hTest _ hunit
  have hnorm (v : E) : ‖v‖ ^ 2 = (inner ℂ v v).re := norm_sq_eq_re_inner (𝕜 := ℂ) v
  have hreal (v : E) : c • v = (c : ℂ) • v := RCLike.real_smul_eq_coe_smul (K := ℂ) c v
  rw [hnorm, J.map_smul, hreal, T.map_smul] at h
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  by_contra! hle
  nlinarith only [h, mul_le_mul_of_nonneg_left hle (sq_nonneg c)]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem split_real_inner (v w s z : E)
    (hvz : (inner ℂ v z).im = 0) (hws : (inner ℂ w s).im = 0) :
    (inner ℂ (v + Complex.I • w) (s + Complex.I • z)).re =
      (inner ℂ v s).re + (inner ℂ w z).re := by
  simp [Complex.mul_re, Complex.mul_im, hvz, hws]

/-- Real tests with real Hilbert and operator pairings retain their full
dimension on complexification. -/
theorem rank_from_real_pairings {k : ℕ} (basis : HilbertBasis ℕ ℂ E) (μ : ℕ → ℝ)
    (T : E →L[ℂ] E) (hEig : ∀ j, T (basis j) = (μ j : ℂ) • basis j)
    (hSq : Summable (fun j => μ j ^ 2)) (J : (Fin k → ℝ) →ₗ[ℝ] E)
    {t : ℝ} (ht : 0 < t)
    (hNormReal : ∀ x y, (inner ℂ (J x) (J y)).im = 0)
    (hTReal : ∀ x y, (inner ℂ (J x) (T (J y))).im = 0)
    (hTest : ∀ x, (∑ i, x i ^ 2) = 1 →
      t * ‖J x‖ ^ 2 < (inner ℂ (J x) (T (J x))).re) :
    ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  classical
  let B := Pi.basisFun ℝ (Fin k)
  let C : (Fin k → ℂ) →ₗ[ℂ] E := ∑ i, (LinearMap.proj i).smulRight (J (B i))
  have hC (x : Fin k → ℝ) : C (fun i => (x i : ℂ)) = J x := by
    have hreal (r : ℝ) (v : E) : r • v = (r : ℂ) • v :=
      RCLike.real_smul_eq_coe_smul (K := ℂ) r v
    have hB := B.sum_repr x
    simp only [B, Pi.basisFun_repr] at hB
    conv_rhs => rw [← hB]
    simp only [C, B, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, hreal]
  apply rank_of_complex_test basis μ T hEig hSq C ht
  intro z hz
  let a : Fin k → ℝ := fun i => (z i).re
  let b : Fin k → ℝ := fun i => (z i).im
  have hzsplit : (fun i => (a i : ℂ)) + Complex.I • (fun i => (b i : ℂ)) = z := by
    funext i
    change (↑(z i).re : ℂ) + Complex.I * (↑(z i).im : ℂ) = z i
    rw [mul_comm, Complex.re_add_im]
  have hsplit : C z = J a + Complex.I • J b := by
    calc
      C z = C ((fun i => (a i : ℂ)) + Complex.I • (fun i => (b i : ℂ))) :=
        congrArg C hzsplit.symm
      _ = _ := by rw [map_add, map_smul, hC, hC]
  have hstrict := unit_test_to_strict J T t hTest
  have hweak (x : Fin k → ℝ) :
      t * (inner ℂ (J x) (J x)).re ≤ (inner ℂ (J x) (T (J x))).re := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hstrict x hx).le
  have hnorm (v : E) : ‖v‖ ^ 2 = (inner ℂ v v).re := norm_sq_eq_re_inner (𝕜 := ℂ) v
  rw [hnorm, hsplit, map_add, map_smul,
    split_real_inner _ _ _ _ (hNormReal a b) (hNormReal b a),
    split_real_inner _ _ _ _ (hTReal a b) (hTReal b a), mul_add]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hz
      funext i
      apply Complex.ext
      · exact congrFun ha i
      · exact congrFun hb i
    exact add_lt_add_of_le_of_lt (hweak a) (hstrict b hb)
  · exact add_lt_add_of_lt_of_le (hstrict a ha) (hweak b)

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.rank_from_real_pairings

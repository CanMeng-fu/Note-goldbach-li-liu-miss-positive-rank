import LiLiuCentralSignedMass
import RemoteReflectionBound

open Finset ArithmeticFunction LiLiuPositiveRank Filter MeasureTheory
open scoped ComplexConjugate

namespace LiLiuRemoteReflection

noncomputable def centralIndices (N : ℕ) : Finset ℕ :=
  (Ico 1 N).filter (fun n => (n : ℝ)/N ∈ Set.Icc (3/8 : ℝ) (5/8))

noncomputable def mangoldtVector {r : ℕ} (s : Fin r → ℂ) (n : ℕ) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 (fun j => (vonMangoldt n : ℂ) * (n : ℂ)^(-(1/2 : ℂ) - s j))

noncomputable def centralReflection {r : ℕ} (N : ℕ) (s : Fin r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  reflectionMatrix (centralIndices N) (fun _ => 1) (mangoldtVector s) (fun n => mangoldtVector s (N-n))

theorem norm_mangoldtVector_apply_le {r N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (hl : (3/8 : ℝ)*N ≤ n) (s : Fin r → ℂ) (hs : ∀ j, 0 ≤ (s j).re) (j : Fin r) :
    ‖mangoldtVector s n j‖ ≤ Real.sqrt (8/(3*(N : ℝ))) * vonMangoldt n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : ‖(n : ℂ)^(-(1/2 : ℂ) - s j)‖ ≤ Real.sqrt (8/(3*(N : ℝ))) := by
    rw [Complex.norm_natCast_cpow_of_pos hn]
    calc
      _ ≤ (n : ℝ)^(-(1/2 : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n : ℝ))
        simp [Complex.sub_re, hs j]
      _ = Real.sqrt (1/(n : ℝ)) := by rw [Real.rpow_neg hnR.le, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
      _ ≤ _ := Real.sqrt_le_sqrt ((div_le_div_iff₀ hnR (by positivity)).2 (by linarith))
  change ‖(vonMangoldt n : ℂ) * (n : ℂ)^(-(1/2 : ℂ) - s j)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right hpow vonMangoldt_nonneg

private lemma norm_vector_le {r N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (hl : (3/8 : ℝ)*N ≤ n) (s : Fin r → ℂ) (hs : ∀ j, 0 ≤ (s j).re) :
    ‖mangoldtVector s n‖ ≤ Real.sqrt r * (Real.sqrt (8/(3*(N : ℝ))) * vonMangoldt n) := by
  let B := Real.sqrt (8/(3*(N : ℝ))) * vonMangoldt n
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) vonMangoldt_nonneg
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _j : Fin r, B^2) := Real.sqrt_le_sqrt
      (sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_mangoldtVector_apply_le hN hn hl s hs j) 2)
    _ = Real.sqrt r * B := by simp [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq hB]

/-- Entrywise atom weights in [0,1] preserve the upper bound from the central Mangoldt mass. -/
theorem norm_centralReflection_weighted_le {r N : ℕ} (hN : 0 < N)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (s : Fin r → ℂ)
    (hs : ∀ j, 0 ≤ (s j).re) (z : EuclideanSpace ℂ (Fin r)) :
    ‖∑ i, ∑ j, conj (z i) * reflectionMatrix (centralIndices N) w (mangoldtVector s)
      (fun n => mangoldtVector s (N-n)) i j * z j‖ ≤
      (8/3 : ℝ) * r * centralMangoldtMass N * ‖z‖^2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let C := Real.sqrt (8/(3*(N : ℝ)))
  have hsum : (∑ n ∈ centralIndices N, w n * ‖mangoldtVector s n‖ * ‖mangoldtVector s (N-n)‖) ≤
      ∑ n ∈ centralIndices N, ((r : ℝ) * (8/(3*(N : ℝ)))) * (vonMangoldt n * vonMangoldt (N-n)) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn
    obtain ⟨hnpos, hnN⟩ := mem_Ico.mp hn₁
    obtain ⟨hnlo, hnhi⟩ := hn₂
    have hm := Nat.cast_sub (R := ℝ) hnN.le
    have hmlo : (3/8 : ℝ)*N ≤ N - (n : ℝ) := by linarith [(div_le_iff₀ hN').1 hnhi]
    have h₁ := norm_vector_le hN hnpos ((le_div_iff₀ hN').1 hnlo) s hs
    have h₂ := norm_vector_le hN (Nat.sub_pos_of_lt hnN) (hm ▸ hmlo) s hs
    calc
      _ ≤ ‖mangoldtVector s n‖ * ‖mangoldtVector s (N-n)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_right (hw n).2 (norm_nonneg _)).trans_eq (one_mul _)
      _ ≤ (Real.sqrt r * (C * vonMangoldt n)) * (Real.sqrt r * (C * vonMangoldt (N-n))) :=
        mul_le_mul h₁ h₂ (norm_nonneg _) (by
          dsimp [C]; positivity [vonMangoldt_nonneg (n := n)])
      _ = _ := by
        calc
          _ = (Real.sqrt r)^2 * C^2 * (vonMangoldt n * vonMangoldt (N-n)) := by ring
          _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt (by positivity : 0 ≤ 8/(3*(N : ℝ)))]
  have he := norm_pairing_le (centralIndices N) w (fun n _ => (hw n).1)
    (mangoldtVector s) (fun n => mangoldtVector s (N-n)) z z
  apply he.trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (norm_nonneg z)) (norm_nonneg z)).trans ?_
  rw [← mul_sum]
  change _ ≤ 8/3 * (r : ℝ) * ((∑ n ∈ centralIndices N, vonMangoldt n * vonMangoldt (N-n)) / N) * ‖z‖^2
  exact le_of_eq (by ring)

/-- The unweighted reflected quadratic form. -/
theorem norm_centralReflection_le {r N : ℕ} (hN : 0 < N) (s : Fin r → ℂ)
    (hs : ∀ j, 0 ≤ (s j).re) (z : EuclideanSpace ℂ (Fin r)) :
    ‖∑ i, ∑ j, conj (z i) * centralReflection N s i j * z j‖ ≤
      (8/3 : ℝ) * r * centralMangoldtMass N * ‖z‖^2 :=
  norm_centralReflection_weighted_le hN (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) s hs z

/-- Coprime reflected atoms under the original frozen small-mass hypothesis, uniformly for r ≤ 2k. -/
theorem eventually_coprime_centralReflection_le :
    let A := ∫ u : ℝ, mirrorProfile u ^ 2
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ A * singularSeries N / (32*k) →
      ∀ r : ℕ, r ≤ 2*k → ∀ s : Fin r → ℂ, (∀ j, 0 ≤ (s j).re) →
      ∀ z : EuclideanSpace ℂ (Fin r),
        ‖∑ i, ∑ j, conj (z i) * reflectionMatrix (centralIndices N)
          (fun n => if n.Coprime N then 1 else 0) (mangoldtVector s)
          (fun n => mangoldtVector s (N-n)) i j * z j‖ ≤ A * singularSeries N / 3 * ‖z‖^2 := by
  intro A
  filter_upwards [eventually_centralMangoldtMass, eventually_ge_atTop (1 : ℕ)] with N hMass hN
  intro k hsmall r hr s hs z
  have hk : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  have hr' : (r : ℝ) ≤ 2*k := by exact_mod_cast hr
  have hm : 0 ≤ centralMangoldtMass N := by
    unfold centralMangoldtMass
    exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      (Nat.cast_nonneg _)
  have h₁ := norm_centralReflection_weighted_le hN (fun n => if n.Coprime N then 1 else 0)
    (by intro n; split <;> norm_num) s hs z
  apply h₁.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h₂ : centralMangoldtMass N ≤ A * singularSeries N / (16*(k:ℝ)) := hMass hsmall
  have h₃ := (le_div_iff₀ (show 0 < 16*(k:ℝ) by positivity)).mp h₂
  have h₄ := mul_le_mul_of_nonneg_right hr' hm
  linarith only [h₃,h₄]

end LiLiuRemoteReflection

#print axioms LiLiuRemoteReflection.norm_mangoldtVector_apply_le
#print axioms LiLiuRemoteReflection.norm_centralReflection_le
#print axioms LiLiuRemoteReflection.norm_centralReflection_weighted_le
#print axioms LiLiuRemoteReflection.eventually_coprime_centralReflection_le

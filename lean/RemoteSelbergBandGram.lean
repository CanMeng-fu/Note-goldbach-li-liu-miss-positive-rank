import ConditionalGoldbach.Proofs.CharacterShortPolynomial
import RemoteRieszCharacterGram

noncomputable section
open ConditionalGoldbach Finset LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

/-- A lower bound for the full Gram form of the short Selberg samples on a band
of unramified primes where the smoothing weight is exactly one. -/
theorem short_sample_prime_band_le {N r : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime N ∧ (p : ℝ) ≤ Real.sqrt (N/2 : ℝ))
    (s z : Fin r → ℂ) :
    (∑ p ∈ S, (Real.log p)^2 * ‖∑ i, z i * (p : ℂ)^(-(1/2+s i))‖^2) ≤
      ‖∑ i, z i • oddSample (fun χ : Character N =>
        -smoothedDirichletPolynomial χ (N/2 : ℝ) (1/2+s i))‖^2 := by
  classical
  let X : ℝ := N/2
  let A := range (⌊X⌋₊ + 1)
  let c (n : ℕ) : ℂ := -((mangoldt n : ℂ)*smoothedPerronWeight X n) *
    (∑ i, z i * (n : ℂ)^(-(1/2+s i)))
  have hX : 1 < X := by
    dsimp [X]
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpoly (χ : Character N) :
      (∑ i, z i * (-smoothedDirichletPolynomial χ X (1/2+s i))) = ∑ n ∈ A, c n * χ n := by
    simp only [smoothedDirichletPolynomial, show ∀ a b : ℂ, a * (-b) = (-a) * b by intros; ring,
      mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    dsimp only [c]
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  have hsample :
      (∑ i, z i • oddSample (fun χ : Character N => -smoothedDirichletPolynomial χ X (1/2+s i))) =
      oddSample (fun χ => ∑ n ∈ A, c n * χ n) := by
    ext χ
    change (∑ i, z i • oddSample (fun ψ : Character N => -smoothedDirichletPolynomial ψ X (1/2+s i))).ofLp χ = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ i, z i*((Real.sqrt (2 / (N.totient : ℝ)) : ℂ) *
      (-smoothedDirichletPolynomial χ.val X (1/2+s i)))) =
      (Real.sqrt (2 / (N.totient : ℝ)) : ℂ) * (∑ n ∈ A, c n * χ.val n)
    rw [← hpoly χ.val, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hsupp (n : ℕ) (_ : n ∈ A) (hn : c n ≠ 0) : 0 < n ∧ 2*n < N := by
    constructor
    · by_contra! h
      have : n = 0 := by omega
      exact hn (by simp [this,c,mangoldt])
    · by_contra! h
      have h' : X ≤ (n : ℝ) := (div_le_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
        (by exact_mod_cast (show N ≤ n*2 by omega))
      exact hn (by simp [c, smoothedPerronWeight_eq_zero_of_le hX n h'])
  change _ ≤ ‖∑ i, z i • oddSample (fun χ : Character N =>
    -smoothedDirichletPolynomial χ X (1/2+s i))‖^2
  rw [hsample, oddSample_norm_sq, odd_character_short_parseval N he hN A c hsupp]
  have hsub : S ⊆ A := by
    intro p hp
    have hle := (hS p hp).2.2
    have hsqrt : Real.sqrt X ≤ X := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hle.trans hsqrt)))
  calc
    _ = ∑ p ∈ S, if p.Coprime N then ‖c p‖^2 else 0 := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hprime,hcop,hpX⟩ := hS p hp
      have hw : smoothedPerronWeight X p = 1 := ite_eq_left hpX
      have hΛ : mangoldt p = Real.log p := ArithmeticFunction.vonMangoldt_apply_prime hprime
      rw [ite_eq_left hcop]
      simp only [c,hw,hΛ,Complex.ofReal_one,mul_one,norm_mul,norm_neg,Complex.norm_real,
        Real.norm_eq_abs,mul_pow,sq_abs]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_sample_prime_band_le

import RemoteShortGram
import RemoteRieszCharacterGram
import Mathlib.Data.Nat.Factorization.Basic

noncomputable section
open ConditionalGoldbach Finset LiLiuRemoteReflection
open scoped ComplexConjugate

namespace LiLiuRemoteShortGram

def shortPolynomial {N : ℕ} (S : Finset ℕ) (v : ℕ → ℝ) (s : ℂ) (χ : Character N) : ℂ :=
  ∑ n ∈ S, (v n : ℂ) * mangoldt n * χ n / (n : ℂ)^(1/2+s)

theorem shortPolynomial_norm_sq_le {N : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 0<n ∧ 2*n<N) (v : ℕ → ℝ)
    (hv : ∀ n ∈ S, 0 ≤ v n ∧ v n ≤ 1) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖oddSample (shortPolynomial (N := N) S v s)‖^2 ≤ ∑ n ∈ S, (mangoldt n)^2/n := by
  let c := fun n : ℕ => (v n : ℂ) * mangoldt n / (n : ℂ)^(1/2+s)
  have hpoly (χ : Character N) : shortPolynomial S v s χ = ∑ n ∈ S, c n * χ n := by
    unfold shortPolynomial
    exact sum_congr rfl fun n _ => by dsimp [c]; ring
  have hg : ‖oddSample (shortPolynomial (N := N) S v s)‖^2 =
      ∑ n ∈ S.filter (fun n => n.Coprime N), ‖c n‖^2 := by
    rw [oddSample_norm_sq]
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hpoly, ← Complex.conj_mul']
    simpa only [mul_comm (starRingEnd ℂ _)] using odd_character_short_gram N he hN S hS c c
  rw [hg]
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)).trans
  apply sum_le_sum
  intro n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (hS n hn).1
  have hΛ : 0 ≤ mangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hden : Real.sqrt n ≤ (n : ℝ)^((1/2+s : ℂ).re) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hS n hn).1)
    simp [Complex.add_re, hs]
  have hnorm : ‖c n‖ ≤ mangoldt n / Real.sqrt n := by
    dsimp [c]
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (hS n hn).1]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv n hn).1, abs_of_nonneg hΛ]
    exact div_le_div₀ hΛ (mul_le_of_le_one_left hΛ (hv n hn).2) (Real.sqrt_pos.mpr hnR) hden
  simpa only [div_pow, Real.sq_sqrt hnR.le] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Counting the multiples of each n in [1,N] and using the divisor identity
for von Mangoldt controls the weighted harmonic sum on any positive subset. -/
theorem mangoldt_harmonic_le {N : ℕ} (hN : 0 < N) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0<n ∧ n≤N) :
    (∑ n ∈ S, mangoldt n / n) ≤ 2 * Real.log N := by
  have divsum (j : ℕ) : (∑ n ∈ S, if n ∣ j+1 then mangoldt n else 0) ≤ Real.log (j+1 : ℕ) := by
    rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2, by omega⟩
    · exact fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hcount (n : ℕ) : (N/n : ℕ) * mangoldt n =
      ∑ j ∈ range N, if n ∣ j+1 then mangoldt n else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
  have htotal : (∑ n ∈ S, (N/n : ℕ) * mangoldt n) ≤ (N : ℝ) * Real.log N := by
    simp_rw [hcount]
    rw [sum_comm]
    calc
      _ ≤ ∑ _j ∈ range N, Real.log N := by
        apply sum_le_sum
        intro j hj
        exact (divsum j).trans (Real.log_le_log (by positivity) (by exact_mod_cast mem_range.mp hj))
      _ = _ := by simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [sum_mul]
  calc
    _ ≤ ∑ n ∈ S, 2 * ((N/n : ℕ) * mangoldt n) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₀,hnN⟩ := hS n hn
      have hd : 1 ≤ N/n := (Nat.le_div_iff_mul_le hn₀).mpr (by simpa)
      have hlt := (Nat.div_lt_iff_lt_mul hn₀).mp (Nat.lt_succ_self (N/n))
      have hmul := Nat.mul_le_mul_right n (show N/n+1 ≤ 2*(N/n) by omega)
      have hreal : (N : ℝ) ≤ 2*((N/n : ℕ) : ℝ)*n := by exact_mod_cast hlt.le.trans hmul
      have hΛ : 0 ≤ mangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
      have hfrac := (div_le_iff₀ hnR).mpr hreal
      calc
        _ = mangoldt n * ((N : ℝ)/n) := by ring
        _ ≤ mangoldt n * (2*((N/n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hfrac hΛ
        _ = _ := by ring
    _ = 2 * ∑ n ∈ S, (N/n : ℕ) * mangoldt n := (mul_sum ..).symm
    _ ≤ _ := by linarith only [htotal]

theorem shortPolynomial_norm_sq_le_log_sq {N : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 0<n ∧ 2*n<N) (v : ℕ → ℝ)
    (hv : ∀ n ∈ S, 0 ≤ v n ∧ v n ≤ 1) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖oddSample (shortPolynomial (N := N) S v s)‖^2 ≤ 2*(Real.log N)^2 := by
  apply (shortPolynomial_norm_sq_le he hN S hS v hv hs).trans
  have hS' (n : ℕ) (hn : n ∈ S) : 0<n ∧ n≤N := by have := hS n hn; omega
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg _
  calc
    _ ≤ ∑ n ∈ S, Real.log N * (mangoldt n / n) := by
      apply sum_le_sum
      intro n hn
      have hΛ : mangoldt n ≤ Real.log N := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (hS' n hn).1) (by exact_mod_cast (hS' n hn).2))
      have hp : 0 ≤ mangoldt n / n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      simpa only [sq, mul_div_assoc] using mul_le_mul_of_nonneg_right hΛ hp
    _ = _ := (mul_sum ..).symm
    _ ≤ 2*(Real.log N)^2 := by
      have h := mul_le_mul_of_nonneg_left (mangoldt_harmonic_le (by omega : 0<N) S hS') hlog
      linarith only [h]

end LiLiuRemoteShortGram

#print axioms LiLiuRemoteShortGram.shortPolynomial_norm_sq_le
#print axioms LiLiuRemoteShortGram.shortPolynomial_norm_sq_le_log_sq

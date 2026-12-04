import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators

open Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem fejer_pair_sum {γ : Type*} (u : Finset γ) (A : γ → ℂ) (c : ℂ) :
    (∑ i ∈ u, ∑ j ∈ u, c * (A i * conj (A j))) =
      c * ((∑ i ∈ u, A i) * conj (∑ j ∈ u, A j)) := by
  rw [map_sum, sum_mul_sum]
  simp only [mul_sum]

theorem fejer_product_sum_re_on {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (P : ι → ℂ) (Q : κ → ℂ) (z : ℂ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ d ∈ t, ∑ e ∈ t,
      (z * (P a * conj (P b)) * (Q d * conj (Q e))).re) =
      z.re * ‖∑ a ∈ s, P a‖^2 * ‖∑ d ∈ t, Q d‖^2 := by
  have he :
      (∑ a ∈ s, ∑ b ∈ s, ∑ d ∈ t, ∑ e ∈ t, z * (P a * conj (P b)) * (Q d * conj (Q e))) =
        z * ((∑ a ∈ s, P a) * conj (∑ b ∈ s, P b)) *
          ((∑ d ∈ t, Q d) * conj (∑ e ∈ t, Q e)) := by
    simp_rw [fejer_pair_sum t Q, ← sum_mul]
    rw [fejer_pair_sum s P]
  simpa only [Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using congrArg Complex.re he

theorem fejer_product_sum_re {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → ℂ) (Q : κ → ℂ) (z : ℂ) :
    (∑ a, ∑ b, ∑ d, ∑ e, (z * (P a * conj (P b)) * (Q d * conj (Q e))).re) =
      z.re * ‖∑ a, P a‖^2 * ‖∑ d, Q d‖^2 :=
  fejer_product_sum_re_on univ univ P Q z

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.fejer_product_sum_re_on
#print axioms LiLiuRemoteSelberg.fejer_product_sum_re

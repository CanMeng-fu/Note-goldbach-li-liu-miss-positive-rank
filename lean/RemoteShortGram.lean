import ConditionalGoldbach.Proofs.Characters

open ConditionalGoldbach Finset
open scoped ComplexConjugate

namespace LiLiuRemoteShortGram

/-- On a set of positive representatives strictly below half the modulus, the odd-character
Gram form is exactly the ordinary inner product on the representatives coprime to the modulus. -/
theorem odd_character_short_gram (N : ℕ) [NeZero N] (hN : Even N) (hN4 : 4 ≤ N)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n ∧ 2 * n < N) (c d : ℕ → ℂ) :
    (2 / (N.totient : ℂ)) * ∑ χ ∈ oddCharacters N,
        (∑ n ∈ S, c n * χ n) * conj (∑ m ∈ S, d m * χ m) =
      ∑ n ∈ S.filter (fun n => n.Coprime N), c n * conj (d n) := by
  classical
  have expand (χ : Character N) :
      (∑ n ∈ S, c n * χ n) * conj (∑ m ∈ S, d m * χ m) =
        ∑ n ∈ S, ∑ m ∈ S, (c n * conj (d m)) * (χ n * conj (χ m)) := by
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    ring
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [sum_comm (s := oddCharacters N) (t := S)]
  simp_rw [mul_sum]
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  have term (m : ℕ) (hm : m ∈ S) :
      (∑ χ ∈ oddCharacters N, 2 / (N.totient : ℂ) * (c n * conj (d m) * (χ n * conj (χ m)))) =
        if m = n then (if n.Coprime N then c n * conj (d n) else 0) else 0 := by
    obtain ⟨hn0, hnN⟩ := hS n hn
    obtain ⟨hm0, hmN⟩ := hS m hm
    obtain ⟨hd, hr⟩ := residue_diagonals (N := N) (by omega) hn0 (by omega) hm0 (by omega)
    have noRef : n + m ≠ N := by omega
    calc
      _ = (c n * conj (d m)) * ((2 / (N.totient : ℂ)) *
            ∑ χ ∈ oddCharacters N, χ n * conj (χ m)) := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro χ _
        ring
      _ = _ := by
        rw [lemma_3_1_odd_orthogonality N hN hN4 n m]
        by_cases h : m = n
        · subst m
          by_cases hc : n.Coprime N <;> simp [hr, noRef, Nat.coprime_mul_iff_left, hc]
        · simp [hd, hr, noRef, h, Ne.symm h]
  rw [sum_congr rfl term]
  simp [hn]

end LiLiuRemoteShortGram

#print axioms LiLiuRemoteShortGram.odd_character_short_gram

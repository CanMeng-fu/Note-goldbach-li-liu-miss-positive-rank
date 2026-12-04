import FuDilatedDiscrepancy
import ConditionalGoldbach.Proofs.Characters

namespace LiLiuDilationShell

open ConditionalGoldbach Finset
open GoldbachSpectral435.FiniteDiscrepancy

/-- For a physical shell with upper endpoint `2*s`, one partner per index costs
one logarithm. Use `M = d*N` and restrict `S` to any of the admissible shifts. -/
theorem one_shift_shell_mass {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {s B : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B)
    (S : Finset ℕ) (partner : ℕ → ℕ) (w : ℕ → ℝ)
    (hupper : ∀ m ∈ S, (m : ℝ) / N ≤ 2 * s)
    (hpartner : ∀ m ∈ S, partner m ≤ M)
    (hw : ∀ m ∈ S, |w m| ≤ B) :
    (∑ m ∈ S, |w m * mangoldt m * mangoldt (partner m)|) / (N : ℝ) ≤
      2 * (Real.log 4 + 4) * s * B * Real.log M := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hX : 0 ≤ (2 * s) * (N : ℝ) := by positivity
  have hsub : S ⊆ Icc 0 ⌊(2 * s) * (N : ℝ)⌋₊ := by
    intro m hm
    exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff hX).2
      ((div_le_iff₀ hNr).mp (hupper m hm))⟩
  have hsum : (∑ m ∈ S, mangoldt m) ≤ (Real.log 4 + 4) * ((2 * s) * (N : ℝ)) := by
    calc
      _ ≤ ∑ m ∈ Icc 0 ⌊(2 * s) * (N : ℝ)⌋₊, mangoldt m :=
        sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Chebyshev.psi _ := (Chebyshev.psi_eq_sum_Icc _).symm
      _ ≤ _ := Chebyshev.psi_le_const_mul_self hX
  apply (div_le_iff₀ hNr).2
  calc
    _ ≤ ∑ m ∈ S, (B * Real.log M) * mangoldt m := by
      apply sum_le_sum
      intro m hm
      have hΛ : 0 ≤ mangoldt m := ArithmeticFunction.vonMangoldt_nonneg
      have hΛp : 0 ≤ mangoldt (partner m) := ArithmeticFunction.vonMangoldt_nonneg
      have hp : mangoldt (partner m) ≤ Real.log M := by
        by_cases hzero : partner m = 0
        · simpa [hzero, mangoldt] using hlog
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hzero)
              (by exact_mod_cast hpartner m hm))
      rw [abs_mul, abs_mul, abs_of_nonneg hΛ, abs_of_nonneg hΛp,
        mul_right_comm (|w m|)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw m hm) hp hΛp hB) hΛ
    _ = (B * Real.log M) * ∑ m ∈ S, mangoldt m := (mul_sum ..).symm
    _ ≤ (B * Real.log M) * ((Real.log 4 + 4) * ((2 * s) * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hB hlog)
    _ = _ := by ring

/-- Below the first reflected diagonal, two strictly positive indices have
zero coefficient in the actual off-diagonal residue sum. -/
theorem offDiagonalSign_eq_zero_of_add_lt {N m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hadd : m + n < N) :
    offDiagonalSign N m n = 0 := by
  obtain ⟨hpos, hneg⟩ := residue_diagonals (N := N) (by omega)
    hm (by omega) hn (by omega)
  by_cases heq : m = n
  · subst n
    simp [offDiagonalSign, residueSign, hneg, ne_of_lt hadd, Nat.coprime_mul_iff_left]
  · simp [offDiagonalSign, residueSign, hpos, hneg, heq, ne_of_lt hadd]

end LiLiuDilationShell

#print axioms LiLiuDilationShell.one_shift_shell_mass
#print axioms LiLiuDilationShell.offDiagonalSign_eq_zero_of_add_lt

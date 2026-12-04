import FuDilatedDiscrepancy

namespace LiLiuResidueSquares

open Finset GoldbachSpectral435 GoldbachSpectral435.FiniteDiscrepancy

noncomputable section

/-- The total real sample weight in one reduced residue class. -/
def residueSample (N M : ℕ) (f : ℝ → ℝ) (a : ZMod N) : ℝ :=
  ∑ m ∈ range M, if m.Coprime N ∧ (m : ZMod N) = a then sampleValue M m f else 0

theorem residueSample_of_not_isUnit {N M : ℕ} (f : ℝ → ℝ) {a : ZMod N}
    (ha : ¬ IsUnit a) : residueSample N M f a = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  apply ite_eq_right
  rintro ⟨hc, rfl⟩
  exact ha ((ZMod.isUnit_iff_coprime m N).2 hc)

private theorem group_samples (N M : ℕ) [NeZero N] (f : ℝ → ℝ) (g : ZMod N → ℝ) :
    ∑ a, residueSample N M f a * g a =
      ∑ n ∈ range M, if n.Coprime N then sampleValue M n f * g n else 0 := by
  classical
  unfold residueSample
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Coprime N
  · simp only [ite_mul, zero_mul, ite_and, ite_eq_left hn, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  · simp only [ite_and, ite_eq_right hn, zero_mul, Finset.sum_const_zero]

private theorem row (N M n : ℕ) (f : ℝ → ℝ) (hn : n ∈ range M) :
    ∑ j ∈ range M, (sampleValue M n f : ℂ) * (sampleValue M j f : ℂ) *
          offDiagonalSign N j n =
      (↑((if n.Coprime N then sampleValue M n f *
          (residueSample N M f n - residueSample N M f (-(n : ZMod N))) else 0) -
          (if n.Coprime N then (sampleValue M n f)^2 else 0)) : ℂ) := by
  classical
  let w := sampleValue M n f
  have pair (j : ℕ) :
      (w : ℂ) * (sampleValue M j f : ℂ) * residueSign N j n =
        (↑(if n.Coprime N then w *
             ((if j.Coprime N ∧ (j : ZMod N) = n then sampleValue M j f else 0) -
              (if j.Coprime N ∧ (j : ZMod N) = -(n : ZMod N) then sampleValue M j f else 0))
           else 0) : ℂ) := by
    simp only [residueSign, Nat.coprime_mul_iff_left]
    split_ifs <;> try (exfalso; tauto)
    all_goals push_cast; ring
  have diag (j : ℕ) :
      (w : ℂ) * (sampleValue M j f : ℂ) * (if j = n ∧ j.Coprime N then 1 else 0) =
        (↑(if j = n then if n.Coprime N then w^2 else 0 else 0) : ℂ) := by
    by_cases he : j = n
    · subst j
      by_cases hc : n.Coprime N
      · simp only [ite_true, true_and, ite_eq_left hc, w, pow_two, mul_one,
          Complex.ofReal_mul]
      · simp [hc]
    · simp [he]
  change (∑ j ∈ range M, (w : ℂ) * (sampleValue M j f : ℂ) * _) = _
  simp_rw [offDiagonalSign, mul_sub, pair, diag]
  rw [Finset.sum_sub_distrib]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub]
  congr 1
  rw [Finset.sum_ite_eq', ite_eq_left hn]
  by_cases hc : n.Coprime N
  · simp only [ite_eq_left hc, residueSample, ← Finset.mul_sum, w]
    rw [Finset.sum_sub_distrib, mul_sub]
  · simp only [ite_eq_right hc, Finset.sum_const_zero]

/-- The real arithmetic term is exactly the odd residue-class energy less its
coprime sample diagonal. Any cutoff M is allowed, in particular M = d * N. -/
theorem arithmetic_re_eq_residue_squares (N M : ℕ) [NeZero N] (f : ℝ → ℝ) :
    (arithmetic N M f).re =
      (1 / 2 : ℝ) * ∑ a : ZMod N, (residueSample N M f a - residueSample N M f (-a))^2 -
      ∑ m ∈ (range M).filter (fun m => m.Coprime N), (sampleValue M m f)^2 := by
  classical
  let S := residueSample N M f
  have hneg : ∑ a : ZMod N, S (-a)^2 = ∑ a : ZMod N, S a^2 :=
    Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => S a^2)
  have hsquare : ∑ a : ZMod N, S a * (S a - S (-a)) =
      (1 / 2 : ℝ) * ∑ a : ZMod N, (S a - S (-a))^2 := by
    have expansion (a : ZMod N) : (S a - S (-a))^2 =
        2 * (S a * (S a - S (-a))) + S (-a)^2 - S a^2 := by ring
    simp_rw [expansion]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hneg]
    ring
  have hrow : (arithmetic N M f).re =
      ∑ n ∈ range M, ((if n.Coprime N then sampleValue M n f * (S n - S (-n)) else 0) -
        (if n.Coprime N then (sampleValue M n f)^2 else 0)) := by
    unfold arithmetic
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun n hn => congrArg Complex.re (row N M n f hn))
  rw [hrow, Finset.sum_sub_distrib, ← group_samples N M f (fun a => S a - S (-a)), hsquare,
    Finset.sum_filter]

end

end LiLiuResidueSquares

#print axioms LiLiuResidueSquares.arithmetic_re_eq_residue_squares

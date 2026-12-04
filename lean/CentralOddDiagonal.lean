import ResidueSquares
import PhysicalCountBridge
import LiLiuCentralSignedMass
import ConditionalGoldbach.Proofs.Characters

namespace LiLiuCentralOddDiagonal

open Finset GoldbachSpectral435 GoldbachSpectral435.FiniteDiscrepancy
open LiLiuResidueSquares LiLiuPositiveRank MeasureTheory Filter ArithmeticFunction

noncomputable def oddGram (N : ℕ) [NeZero N] (f : ℝ → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ a : ZMod N, (residueSample N N f a - residueSample N N f (-a))^2

noncomputable def sampleDiagonal (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (range N).filter (fun n => n.Coprime N), (sampleValue N n f)^2

private theorem off_pair {N n j : ℕ} (hp : 0 < n) (hb : n < N) (jp : 0 < j) (jb : j < N) :
    offDiagonalSign N j n =
      if j = N-n ∧ n.Coprime N then (-1 : ℂ) else 0 := by
  obtain ⟨hpos, hneg⟩ := ConditionalGoldbach.residue_diagonals (by omega : 0 < N) jp jb hp hb
  have hsum : j+n=N ↔ j=N-n := by omega
  simp only [offDiagonalSign, residueSign, hpos, hneg, hsum]
  have href : j = N-n → n.Coprime N → j.Coprime N := fun h c =>
    h ▸ (Nat.coprime_self_sub_left hb.le).mpr c
  by_cases hc : Nat.Coprime (j*n) N
  · obtain ⟨hj, hn⟩ := Nat.coprime_mul_iff_left.mp hc
    simp only [ite_eq_left hc, ite_and, ite_eq_left hj, ite_eq_left hn]
    by_cases a : j = n <;> by_cases b : j = N-n
    · simp only [ite_eq_left a, ite_eq_left b]; norm_num
    · simp only [ite_eq_left a, ite_eq_right b]; norm_num
    · simp only [ite_eq_right a, ite_eq_left b]; norm_num
    · simp only [ite_eq_right a, ite_eq_right b]; norm_num
  · have hfalse : ¬(j = n ∧ j.Coprime N) := by
      rintro ⟨rfl, h⟩
      exact hc (Nat.coprime_mul_iff_left.mpr ⟨h,h⟩)
    have hnfalse : ¬(j = N-n ∧ n.Coprime N) := fun ⟨h, hn⟩ =>
      hc (Nat.coprime_mul_iff_left.mpr ⟨href h hn, hn⟩)
    simp only [ite_eq_right hc, ite_eq_right hfalse, ite_eq_right hnfalse, sub_zero]

private theorem arithmetic_re (N : ℕ) [NeZero N] (f : ℝ → ℝ) :
    (arithmetic N N f).re = -ConditionalGoldbach.goldbach N f := by
  classical
  let w := fun n => sampleValue N n f
  have hz : w 0 = 0 := by simp [w, sampleValue, ConditionalGoldbach.mangoldt]
  have hr (n : ℕ) (hn : n ∈ range N) :
      ∑ j ∈ range N, (w n : ℂ)*(w j : ℂ)*offDiagonalSign N j n =
        (↑(-(if 0 < n ∧ n.Coprime N then w n * w (N-n) else 0)) : ℂ) := by
    have hb := mem_range.mp hn
    by_cases h0 : n = 0
    · subst n
      simp [hz]
    have hp : 0 < n := Nat.pos_of_ne_zero h0
    have hNn : 0 < N-n := by omega
    have hd : N-n ∈ range N := mem_range.mpr (by omega)
    have term (j : ℕ) (hj : j ∈ range N) :
        (w n : ℂ)*(w j : ℂ)*offDiagonalSign N j n =
          if j=N-n then (↑(if n.Coprime N then -(w n*w (N-n)) else 0) : ℂ) else 0 := by
      by_cases hj0 : j = 0
      · subst j
        simp [hz, Nat.ne_of_lt hNn]
      rw [off_pair hp hb (Nat.pos_of_ne_zero hj0) (mem_range.mp hj)]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl term, Finset.sum_ite_eq', ite_eq_left hd]
    by_cases hc : n.Coprime N
    · simp only [ite_eq_left hc, ite_eq_left (And.intro hp hc)]
    · have hnc : ¬(0 < n ∧ n.Coprime N) := fun h => hc h.2
      simp only [ite_eq_right hc, ite_eq_right hnc, neg_zero]
  have ha : (arithmetic N N f).re =
      -(∑ n ∈ range N, if 0<n ∧ n.Coprime N then w n*w (N-n) else 0) := by
    unfold arithmetic
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    exact sum_congr rfl (fun n hn => congrArg Complex.re (hr n hn))
  rw [ha]
  congr 1
  unfold ConditionalGoldbach.goldbach
  rw [Finset.sum_range_succ, ite_eq_right (by omega : ¬(0<N ∧ N<N ∧
    Nat.Coprime (N*(N-N)) N)), add_zero, Finset.mul_sum]
  apply sum_congr rfl
  intro n hn
  have hb : n < N := mem_range.mp hn
  have hc : Nat.Coprime (n*(N-n)) N ↔ n.Coprime N := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_self_sub_left hb.le, and_self]
  simp only [hc, and_iff_right hb, mul_ite, mul_zero]
  split_ifs <;> try rfl
  dsimp [w, sampleValue]
  have hs := Real.sq_sqrt (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  have hnz : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  field_simp
  linear_combination -hs * (ConditionalGoldbach.mangoldt n * ConditionalGoldbach.mangoldt (N-n) *
    f ((n : ℝ)/N) * f (((N-n : ℕ) : ℝ)/N))

/-- At dilation one the full coprime sample diagonal splits exactly into the
folded odd energy and the original weighted reflected pairing. -/
theorem oddGram_add_goldbach (N : ℕ) [NeZero N] (f : ℝ → ℝ) :
    oddGram N f + ConditionalGoldbach.goldbach N f = sampleDiagonal N f := by
  have h := arithmetic_re_eq_residue_squares N N f
  rw [arithmetic_re] at h
  change -ConditionalGoldbach.goldbach N f = oddGram N f - sampleDiagonal N f at h
  linarith

private theorem mirror_goldbach_le {N r : ℕ} [NeZero N] (hr : 0 < r)
    (x : Fin (2*r) → ℝ) (hx : (∑ i, x i^2) = 1) :
    ConditionalGoldbach.goldbach N (mirrorTest r x) ≤
      (8 * (r : ℝ) / (∫ u : ℝ, mirrorProfile u^2)) * centralMangoldtMass N := by
  let A := ∫ u : ℝ, mirrorProfile u^2
  let B := 8*(r : ℝ)/A
  have hB : 0 ≤ B := div_nonneg (by positivity) mirror_mass_pos.le
  have hnz : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [LiLiuPhysicalCountBridge.count_agrees]
  change _ ≤ B * ((_ : ℝ) / N)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  apply sum_le_sum
  intro m hm
  have hlt := (mem_Ico.mp hm).2.le
  have href : (((N-m : ℕ) : ℝ)/N) = 1 - (m : ℝ)/N := by
    rw [Nat.cast_sub hlt, sub_div, div_self hnz]
  rw [href, mirrorTest_reflect]
  have hp : 0 ≤ vonMangoldt m * vonMangoldt (N-m) := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  split_ifs with hc hwin hwin
  · calc
      _ = (vonMangoldt m * vonMangoldt (N-m)) * (mirrorTest r x ((m : ℝ)/N))^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mirrorTest_sq_le hr x hx _) hp).trans_eq (mul_comm _ _)
  · simp [mirrorTest_eq_zero_of_outside hr x hwin]
  · exact mul_nonneg hB hp
  · simp

/-- The frozen small-mass assumption forces the odd residue energy to cover
the coprime diagonal up to σ/2, uniformly in the mirror direction and scale. -/
theorem eventually_mirror_oddGram_lower :
    let A := ∫ u : ℝ, mirrorProfile u^2
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ A * singularSeries N / (32*k) →
      ∀ r : ℕ, 0 < r → r ≤ k → ∀ x : Fin (2*r) → ℝ, (∑ i, x i^2) = 1 →
        sampleDiagonal N (mirrorTest r x) - singularSeries N / 2 ≤ oddGram N (mirrorTest r x) := by
  intro A
  filter_upwards [eventually_centralMangoldtMass] with N hm
  intro instN k hsmall r hr hrk x hx
  have hA : 0 < A := mirror_mass_pos
  have hk : (0 : ℝ) < k := by exact_mod_cast (hr.trans_le hrk)
  have hnon : 0 ≤ centralMangoldtMass N :=
    div_nonneg (sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))
      (Nat.cast_nonneg N)
  have hbound : ConditionalGoldbach.goldbach N (mirrorTest r x) ≤ singularSeries N / 2 := calc
    _ ≤ (8*(r : ℝ)/A)*centralMangoldtMass N := mirror_goldbach_le hr x hx
    _ ≤ (8*(k : ℝ)/A)*centralMangoldtMass N := by gcongr
    _ ≤ (8*(k : ℝ)/A)*(A*singularSeries N/(16*k)) :=
      mul_le_mul_of_nonneg_left (hm hsmall) (by positivity)
    _ = _ := by field_simp; ring
  linarith only [oddGram_add_goldbach N (mirrorTest r x), hbound]

end LiLiuCentralOddDiagonal

#print axioms LiLiuCentralOddDiagonal.oddGram_add_goldbach
#print axioms LiLiuCentralOddDiagonal.eventually_mirror_oddGram_lower

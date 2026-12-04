import LiLiuMirrorPointwise
import Samples

namespace LiLiuPositiveRank

open ConditionalGoldbach GoldbachSpectral435 Finset MeasureTheory

noncomputable def mirrorPrimeCell (N r : ℕ) (i : Fin (2*r)) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ p.Coprime N ∧
    (p : ℝ)/N ∈ Set.Ioc (mirrorStart r i + mirrorWidth r/4)
      (mirrorStart r i + 3*mirrorWidth r/4)

noncomputable def mirrorDiagonalConstant : ℝ :=
  Real.exp (-16/3) ^ 2 / (2 * (∫ v : ℝ, mirrorProfile v ^ 2))

theorem mirrorDiagonalConstant_pos : 0 < mirrorDiagonalConstant :=
  div_pos (sq_pos_of_pos (Real.exp_pos _)) (mul_pos (by norm_num) mirror_mass_pos)

theorem mirrorProfile_plateau {v : ℝ} (hv : v ∈ Set.Icc (1/4 : ℝ) (3/4)) :
    Real.exp (-16/3) ≤ mirrorProfile v := by
  obtain ⟨hl, hu⟩ := hv
  have hint : 0 < v ∧ v < 1 := ⟨by linarith, by linarith⟩
  simp [mirrorProfile, hint]
  have hprod : 3/16 ≤ v*(1-v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  apply (le_div_iff₀ (by linarith : 0 < v*(1-v))).mpr
  linarith

private theorem plateau_cell_pos {r : ℕ} (hr : 0 < r) {i : Fin (2*r)} {u : ℝ}
    (hu : u ∈ Set.Ioc (mirrorStart r i + mirrorWidth r/4)
      (mirrorStart r i + 3*mirrorWidth r/4)) :
    Real.exp (-16/3) ≤ mirrorCell r i u := by
  have hw := mirrorWidth_pos hr
  apply mirrorProfile_plateau
  constructor
  · apply (le_div_iff₀ hw).mpr
    linarith [hu.1]
  · apply (div_le_iff₀ hw).mpr
    linarith [hu.2]

theorem mirrorTest_sq_ge_on_plateau {r : ℕ} (hr : 0 < r) (a : Fin (2*r) → ℝ)
    (i : Fin (2*r)) {u : ℝ} (hu : u ∈ Set.Ioc (mirrorStart r i + mirrorWidth r/4)
      (mirrorStart r i + 3*mirrorWidth r/4)) :
    (a i)^2 * (mirrorDiagonalConstant / mirrorWidth r) ≤ (mirrorTest r a u)^2 := by
  classical
  have hw := mirrorWidth_pos hr
  have hl := plateau_cell_pos hr hu
  have hcell := (Real.exp_pos _).trans_le hl
  have hz : mirrorCell r i (1-u) = 0 := by
    by_contra hn
    linarith [(mirrorCell_left hr hn).2, (mirrorCell_left hr hcell.ne').2]
  let A := ∫ v : ℝ, mirrorProfile v ^ 2
  have hA : 0 < A := mirror_mass_pos
  have hD : 0 < 2 * mirrorWidth r * A := by positivity
  have hB : mirrorBump r i u ≠ 0 := by
    unfold mirrorBump
    rw [hz, add_zero]
    exact (div_pos hcell (Real.sqrt_pos.mpr hD)).ne'
  have hsingle : mirrorTest r a u = a i * mirrorBump r i u := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      have hzero : mirrorBump r j u = 0 := by
        by_contra hj
        exact hji (mirrorBump_unique hr hj hB)
      simp [hzero]
    · simp
  rw [hsingle, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change (Real.exp (-16/3) ^ 2 / (2*A)) / mirrorWidth r ≤
    ((mirrorCell r i u + mirrorCell r i (1-u)) / Real.sqrt (2*mirrorWidth r*A))^2
  rw [hz, add_zero, div_pow, Real.sq_sqrt hD.le, div_div, mul_right_comm 2 A]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hl 2) hD.le

/-- Single-prime mass on the left middle half of each cell controls the
normalized coprime sample diagonal at M = N for every real coefficient vector. -/
theorem mirror_coprime_diagonal_lower {N r : ℕ} (hr : 0 < r) (A₀ : ℝ)
    (hcell : ∀ i, A₀ * mirrorWidth r ≤
      (∑ p ∈ mirrorPrimeCell N r i, Real.log (p : ℝ)^2)/(N : ℝ))
    (a : Fin (2*r) → ℝ) :
    mirrorDiagonalConstant * A₀ * (∑ i, a i ^ 2) ≤
      ∑ p ∈ (range N).filter (fun p => p.Coprime N), (sampleValue N p (mirrorTest r a))^2 := by
  classical
  let cells := mirrorPrimeCell N r
  let d := fun p => (sampleValue N p (mirrorTest r a))^2
  have hw := mirrorWidth_pos hr
  have hc := mirrorDiagonalConstant_pos
  have hlocal (i : Fin (2*r)) : mirrorDiagonalConstant * A₀ * (a i)^2 ≤
      ∑ p ∈ cells i, d p := by
    let b := (a i)^2 * (mirrorDiagonalConstant / mirrorWidth r)
    have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) (div_nonneg hc.le hw.le)
    have hlow := mul_le_mul_of_nonneg_right (hcell i) hb
    have hid : A₀ * mirrorWidth r * b = mirrorDiagonalConstant * A₀ * (a i)^2 := by
      dsimp [b]
      field_simp
    rw [hid] at hlow
    apply hlow.trans
    change (∑ p ∈ cells i, Real.log (p : ℝ)^2)/(N : ℝ)*b ≤ _
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hprime, _, hu⟩ := (Finset.mem_filter.mp hp).2
    have hpt := mirrorTest_sq_ge_on_plateau hr a i hu
    have hlog : 0 ≤ Real.log (p:ℝ)^2 / (N:ℝ) := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    apply (mul_le_mul_of_nonneg_left hpt hlog).trans_eq
    change _ = (mangoldt p * mirrorTest r a ((p : ℝ)/N) / Real.sqrt N)^2
    rw [show mangoldt p = Real.log p from ArithmeticFunction.vonMangoldt_apply_prime hprime,
      div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]
    ring
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin (2*r)))) cells := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact hij (mirrorCell_unique hr
      ((Real.exp_pos _).trans_le (plateau_cell_pos hr (Finset.mem_filter.mp hi).2.2.2)).ne'
      ((Real.exp_pos _).trans_le (plateau_cell_pos hr (Finset.mem_filter.mp hj).2.2.2)).ne')
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => hlocal i)).trans
  rw [← Finset.sum_biUnion hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.2.1⟩
  · exact fun p _ _ => sq_nonneg _

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.mirror_coprime_diagonal_lower

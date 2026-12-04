import LiLiuMirrorPointwise

namespace LiLiuPositiveRank

open MeasureTheory

theorem integral_translate_scale (g : ℝ → ℝ) (b : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ u : ℝ, g ((u - b) / w)) = w * ∫ u : ℝ, g u := by
  rw [integral_sub_right_eq_self (fun x : ℝ => g (x/w)) b,
    Measure.integral_comp_div, abs_of_pos hw, smul_eq_mul]

theorem disjoint_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (h : ∀ i j, v i ≠ 0 → v j ≠ 0 → i = j) :
    (∑ i, v i)^2 = ∑ i, (v i)^2 := by
  classical
  by_cases he : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := he
    have hz : ∀ j, j ≠ i → v j = 0 := by
      intro j hji
      by_contra hj
      exact hji (h j i hj hi)
    rw [Finset.sum_eq_single i (fun j _ hji => hz j hji) (by simp),
      Finset.sum_eq_single i (fun j _ hji => by simp [hz j hji]) (by simp)]
  · push Not at he
    simp [he]

private theorem cell_sq_integrable {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) :
    Integrable (fun u : ℝ => mirrorCell r i u ^ 2) := by
  have hf : Integrable (fun u : ℝ => mirrorProfile u ^ 2) :=
    (mirror_smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (by simpa [sq] using (mirror_compact.mul_right (f' := mirrorProfile)))
  exact (hf.comp_div (mirrorWidth_pos hr).ne').comp_sub_right _

private theorem bump_sq_identity {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) (u : ℝ) :
    mirrorBump r i u ^ 2 =
      (mirrorCell r i u ^ 2 + mirrorCell r i (1-u) ^ 2) /
        (2 * mirrorWidth r * (∫ v : ℝ, mirrorProfile v ^ 2)) := by
  have hd := mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) (mirrorWidth_pos hr)) mirror_mass_pos
  rw [mirrorBump, div_pow, Real.sq_sqrt hd.le]
  by_cases h : mirrorCell r i u = 0
  · simp [h]
  · have hz : mirrorCell r i (1-u) = 0 := by
      by_contra hh
      linarith [(mirrorCell_left hr h).2, (mirrorCell_left hr hh).2]
    simp [hz]

theorem mirrorBump_sq_integrable {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) :
    Integrable (fun u : ℝ => mirrorBump r i u ^ 2) := by
  simp_rw [bump_sq_identity hr]
  have hf := cell_sq_integrable hr i
  exact (hf.add (hf.comp_sub_left 1)).div_const _

theorem mirrorBump_mass_one {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) :
    (∫ u : ℝ, mirrorBump r i u ^ 2) = 1 := by
  simp_rw [bump_sq_identity hr]
  have hf := cell_sq_integrable hr i
  rw [integral_div, integral_add hf (hf.comp_sub_left 1),
    integral_sub_left_eq_self (fun u : ℝ => mirrorCell r i u ^ 2) volume 1]
  have hscale := integral_translate_scale (fun v : ℝ => mirrorProfile v ^ 2)
    (mirrorStart r i) (mirrorWidth_pos hr)
  change (∫ u : ℝ, mirrorCell r i u ^ 2) = _ at hscale
  rw [hscale]
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) (mirrorWidth_pos hr).ne')
    mirror_mass_pos.ne')).2
  ring

/-- Exact Lebesgue mass for every real direction in the frozen mirror family. -/
theorem mirrorTest_mass {r : ℕ} (hr : 0 < r) (a : Fin (2*r) → ℝ) :
    (∫ u : ℝ, mirrorTest r a u ^ 2) = ∑ i, a i ^ 2 := by
  have hfun (u : ℝ) : mirrorTest r a u ^ 2 = ∑ i, a i ^ 2 * mirrorBump r i u ^ 2 := by
    unfold mirrorTest
    simp_rw [← mul_pow]
    apply disjoint_sum_sq
    intro i j hi hj
    exact mirrorBump_unique hr (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
  simp_rw [hfun]
  rw [integral_finsetSum _ (fun i _ => (mirrorBump_sq_integrable hr i).const_mul _)]
  simp_rw [integral_const_mul, mirrorBump_mass_one hr, mul_one]

end LiLiuPositiveRank

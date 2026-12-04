import LiLiuMirrorEnergy

namespace LiLiuPositiveRank

open MeasureTheory

private theorem deriv_eq_zero_at_zero_of_nonneg {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) {u : ℝ} (hu : f u = 0) : deriv f u = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with v
  simpa [hu] using hf v

private theorem cell_nonneg {r : ℕ} (i : Fin (2*r)) (u : ℝ) : 0 ≤ mirrorCell r i u := by
  unfold mirrorCell mirrorProfile
  split_ifs <;> positivity

private theorem bump_nonneg {r : ℕ} (i : Fin (2*r)) (u : ℝ) : 0 ≤ mirrorBump r i u :=
  div_nonneg (add_nonneg (cell_nonneg i u) (cell_nonneg i (1-u))) (Real.sqrt_nonneg _)

/-- Even at shared cell boundaries a nonzero derivative requires a nonzero bump. -/
theorem mirrorBump_ne_zero_of_deriv_ne_zero {r : ℕ} {i : Fin (2*r)} {u : ℝ}
    (h : deriv (mirrorBump r i) u ≠ 0) : mirrorBump r i u ≠ 0 :=
  fun hz => h (deriv_eq_zero_at_zero_of_nonneg (bump_nonneg i) hz)

theorem mirrorCell_hasDerivAt {r : ℕ} (i : Fin (2*r)) (u : ℝ) :
    HasDerivAt (mirrorCell r i)
      (deriv mirrorProfile ((u - mirrorStart r i) / mirrorWidth r) / mirrorWidth r) u := by
  have h := ((mirror_smooth.differentiable (by simp) _).hasDerivAt).comp u
    (((hasDerivAt_id u).sub_const (mirrorStart r i)).div_const (mirrorWidth r))
  change HasDerivAt (fun x : ℝ => mirrorProfile ((x - mirrorStart r i) / mirrorWidth r)) _ u
  simpa [Function.comp_def, div_eq_mul_inv] using h

theorem mirrorBump_hasDerivAt {r : ℕ} (i : Fin (2*r)) (u : ℝ) :
    HasDerivAt (mirrorBump r i)
      ((deriv (mirrorCell r i) u - deriv (mirrorCell r i) (1-u)) /
        Real.sqrt (2 * mirrorWidth r * (∫ v : ℝ, mirrorProfile v ^ 2))) u := by
  have hc (v : ℝ) := (mirrorCell_hasDerivAt i v).differentiableAt.hasDerivAt
  have href := (hc (1-u)).comp u ((hasDerivAt_id u).const_sub 1)
  change HasDerivAt (fun x : ℝ => (mirrorCell r i x + mirrorCell r i (1-x)) /
    Real.sqrt (2 * mirrorWidth r * (∫ v : ℝ, mirrorProfile v ^ 2))) _ u
  simpa [Function.comp_def, sub_eq_add_neg] using
    ((hc u).add href).div_const (Real.sqrt (2 * mirrorWidth r * (∫ v : ℝ, mirrorProfile v ^ 2)))

private theorem cell_deriv_sq_integrable {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) :
    Integrable (fun u : ℝ => deriv (mirrorCell r i) u ^ 2) := by
  have hf : Integrable (fun v : ℝ => deriv mirrorProfile v ^ 2) :=
    ((mirror_smooth.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using (mirror_compact.deriv.mul_right (f' := deriv mirrorProfile)))
  have h := (hf.comp_div (mirrorWidth_pos hr).ne').comp_sub_right (mirrorStart r i)
  simp_rw [(mirrorCell_hasDerivAt i _).deriv, div_pow]
  exact h.div_const _

private theorem cell_deriv_energy {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) :
    (∫ u : ℝ, deriv (mirrorCell r i) u ^ 2) =
      (∫ v : ℝ, deriv mirrorProfile v ^ 2) / mirrorWidth r := by
  simp_rw [(mirrorCell_hasDerivAt i _).deriv, div_pow]
  rw [integral_div, integral_translate_scale (fun v : ℝ => deriv mirrorProfile v ^ 2)
    (mirrorStart r i) (mirrorWidth_pos hr)]
  field_simp [(mirrorWidth_pos hr).ne']

private theorem bump_deriv_sq_identity {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) (u : ℝ) :
    deriv (mirrorBump r i) u ^ 2 =
      (deriv (mirrorCell r i) u ^ 2 + deriv (mirrorCell r i) (1-u) ^ 2) /
        (2 * mirrorWidth r * (∫ v : ℝ, mirrorProfile v ^ 2)) := by
  have hd := mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) (mirrorWidth_pos hr)) mirror_mass_pos
  rw [(mirrorBump_hasDerivAt i u).deriv, div_pow, Real.sq_sqrt hd.le]
  by_cases h : mirrorCell r i u = 0
  · simp [deriv_eq_zero_at_zero_of_nonneg (cell_nonneg i) h]
  · have hz : mirrorCell r i (1-u) = 0 := by
      by_contra hh
      linarith [(mirrorCell_left hr h).2, (mirrorCell_left hr hh).2]
    simp [deriv_eq_zero_at_zero_of_nonneg (cell_nonneg i) hz]

theorem mirrorBump_deriv_sq_integrable {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) :
    Integrable (fun u : ℝ => deriv (mirrorBump r i) u ^ 2) := by
  simp_rw [bump_deriv_sq_identity hr]
  have h := cell_deriv_sq_integrable hr i
  exact (h.add (h.comp_sub_left 1)).div_const _

theorem mirrorBump_deriv_energy {r : ℕ} (hr : 0 < r) (i : Fin (2*r)) :
    (∫ u : ℝ, deriv (mirrorBump r i) u ^ 2) =
      (16 * (r : ℝ))^2 * (∫ v : ℝ, deriv mirrorProfile v ^ 2) /
        (∫ v : ℝ, mirrorProfile v ^ 2) := by
  simp_rw [bump_deriv_sq_identity hr]
  have h := cell_deriv_sq_integrable hr i
  rw [integral_div, integral_add h (h.comp_sub_left 1),
    integral_sub_left_eq_self (fun u : ℝ => deriv (mirrorCell r i) u ^ 2) volume 1,
    cell_deriv_energy hr]
  dsimp [mirrorWidth]
  have hr' : (r : ℝ) ≠ 0 := by positivity
  field_simp [mirror_mass_pos.ne']
  ring

/-- Exact derivative energy in each direction of the frozen mirror family. -/
theorem mirrorTest_deriv_energy {r : ℕ} (hr : 0 < r) (a : Fin (2*r) → ℝ) :
    (∫ u : ℝ, deriv (mirrorTest r a) u ^ 2) =
      ((16 * (r : ℝ))^2 * (∫ v : ℝ, deriv mirrorProfile v ^ 2) /
        (∫ v : ℝ, mirrorProfile v ^ 2)) * ∑ i, a i ^ 2 := by
  have hfun (u : ℝ) : deriv (mirrorTest r a) u ^ 2 =
      ∑ i, a i ^ 2 * deriv (mirrorBump r i) u ^ 2 := by
    have hh (i : Fin (2*r)) :=
      (mirrorBump_hasDerivAt i u).differentiableAt.hasDerivAt.const_mul (a i)
    have hs := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hh i)).deriv
    change deriv (mirrorTest r a) u = _ at hs
    rw [hs]
    simp_rw [← mul_pow]
    apply disjoint_sum_sq
    intro i j hi hj
    exact mirrorBump_unique hr (mirrorBump_ne_zero_of_deriv_ne_zero (right_ne_zero_of_mul hi))
      (mirrorBump_ne_zero_of_deriv_ne_zero (right_ne_zero_of_mul hj))
  simp_rw [hfun]
  rw [integral_finsetSum _ (fun i _ => (mirrorBump_deriv_sq_integrable hr i).const_mul _)]
  simp_rw [integral_const_mul, mirrorBump_deriv_energy hr]
  rw [← Finset.sum_mul, mul_comm]

end LiLiuPositiveRank

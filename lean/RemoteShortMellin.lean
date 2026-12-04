import RemoteStripDiagonal

namespace LiLiuRemotePole

open ConditionalGoldbach Filter
open scoped Topology

/-- The diagonal series on the shrinking strip. -/
noncomputable def shortMoment (N : ℕ) (u : ℂ) : ℂ := diagonalSeries N (stripWidth N u)

/-- Real exponentially tilted diagonal weight at the logarithmic coordinate log n / log N. -/
noncomputable def shortWeight (N : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if n.Coprime N then (mangoldt n)^2 / n * Real.exp (-c * (Real.log n / Real.log N)) else 0

theorem shortWeight_nonneg (N : ℕ) (c : ℝ) (n : ℕ) : 0 ≤ shortWeight N c n := by
  unfold shortWeight
  split <;> positivity

theorem shortWeight_term (N : ℕ) (c : ℝ) (n : ℕ) :
    (if 0 < n ∧ n.Coprime N then
        (mangoldt n : ℂ)^2 / (n : ℂ)^(1 + stripWidth N (c : ℂ)) else 0) =
      (shortWeight N c n : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [shortWeight, mangoldt]
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases hc : n.Coprime N
  · rw [ite_eq_left ⟨Nat.pos_of_ne_zero hn, hc⟩, shortWeight, ite_eq_left hc]
    have hexp : 1 + stripWidth N (c : ℂ) = ((1 + c / Real.log N : ℝ) : ℂ) := by
      simp [stripWidth]
    rw [hexp, ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow hp.le,
      ← Complex.ofReal_pow, ← Complex.ofReal_div]
    congr 1
    rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_def_of_pos hp,
      show -c * (Real.log n / Real.log N) = -(Real.log n * (c / Real.log N)) by ring,
      Real.exp_neg]
    ring
  · have h : ¬ (0 < n ∧ n.Coprime N) := fun h => hc h.2
    simp only [ite_eq_right h, shortWeight, ite_eq_right hc, Complex.ofReal_zero]

/-- The equality of series uses Lean's zero conventions even for n=0. -/
theorem shortWeight_tsum_eq_diagonal (N : ℕ) (c : ℝ) :
    (↑(∑' n, shortWeight N c n) : ℂ) = diagonalSeries N (stripWidth N (c : ℂ)) := by
  rw [Complex.ofReal_tsum]
  exact tsum_congr (fun n => (shortWeight_term N c n).symm)

theorem shortWeight_summable {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) :
    Summable (shortWeight N c) := by
  have hs := diagonalSeries_summable N (stripWidth_re_pos hN (u := (c : ℂ)) (by simpa using hc))
  apply hs.congr
  intro n
  have hh := congrArg norm (shortWeight_term N c n)
  simpa only [apply_ite norm, norm_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (shortWeight_nonneg N c n)] using hh

/-- The normalized real Laplace moment tends to c⁻² along all natural moduli. -/
theorem shortWeight_normalized_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => (∑' n, shortWeight N c n) / (Real.log N)^2) atTop (𝓝 (1/c^2)) := by
  have hh := LiLiuRemoteDiagonal.strip_diagonal_tendsto_one (c : ℂ) (by simpa using hc)
  have hreal : Tendsto (fun N : ℕ => (c / Real.log N)^2 * ∑' n, shortWeight N c n)
      atTop (𝓝 1) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hh
    change Tendsto (fun N : ℕ => ((stripWidth N (c : ℂ))^2 *
      diagonalSeries N (stripWidth N (c : ℂ))).re) atTop (𝓝 1) at h
    apply h.congr
    intro N
    rw [← shortWeight_tsum_eq_diagonal]
    simp only [stripWidth, ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  apply (hreal.div_const (c^2)).congr
  intro N
  rw [div_pow]
  field_simp [hc.ne']

end LiLiuRemotePole

#print axioms LiLiuRemotePole.shortWeight_term
#print axioms LiLiuRemotePole.shortWeight_summable
#print axioms LiLiuRemotePole.shortWeight_normalized_tendsto

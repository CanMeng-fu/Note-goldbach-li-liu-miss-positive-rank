import RemoteHalfMass

open Finset Filter
open scoped Topology

namespace LiLiuRemoteMoment

/-- Uniform variation bound on the change from the full cutoff to the half cutoff. -/
theorem weighted_cut_diff_le (N : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑' n, if 2*n < N then (atomMass N n : ℂ) * f n else 0) -
      (∑' n, if n < N then (atomMass N n : ℂ) * f n else 0)‖ ≤
      (∑' n, if n < N then atomMass N n else 0) -
        (∑' n, if 2*n < N then atomMass N n else 0) := by
  have cut {E : Type} [NormedAddCommGroup E] (g : ℕ → E) (k : ℕ) (hk : 0 < k) :
      (∑' n, if k*n < N then g n else 0) =
        ∑ n ∈ range N, if k*n < N then g n else 0 := by
    apply tsum_eq_sum
    intro n hn
    have hle : n ≤ k * n := by simpa using Nat.mul_le_mul_right n hk
    simp only [mem_range] at hn
    simp [show ¬ k*n < N by omega]
  have h1 {E : Type} [NormedAddCommGroup E] (g : ℕ → E) :
      (∑' n, if n < N then g n else 0) = ∑ n ∈ range N, if n < N then g n else 0 := by
    simpa only [one_mul] using cut g 1 (by decide)
  let w := fun n => (atomMass N n : ℂ) * f n
  change ‖(∑' n, if 2*n < N then w n else 0) - (∑' n, if n < N then w n else 0)‖ ≤ _
  rw [cut w 2 (by decide), h1 w, h1 (atomMass N), cut (atomMass N) 2 (by decide),
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun n hn => ?_))
  have hnN := mem_range.mp hn
  by_cases hh : 2*n < N
  · simp [hh, hnN]
  · simpa [w, hh, hnN, Complex.norm_real, Real.norm_of_nonneg (atomMass_nonneg N n)] using
      mul_le_mul_of_nonneg_left (hf n) (atomMass_nonneg N n)

theorem full_sample_tendsto :
    Tendsto (fun N : ℕ => ∑' n, if n < N then atomMass N n else 0) atTop
      (𝓝 (1 - 2 * Real.exp (-1))) := by
  have h := prime_cut_limit 1 (by norm_num)
  rw [model_cut_value 1 (by norm_num)] at h
  norm_num only [one_add_one_eq_two] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, atomMass, LiLiuRemotePole.shortWeight, ConditionalGoldbach.mangoldt]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have he : Real.log n / Real.log N < 1 ↔ n < N := by
    rw [div_lt_one hl, Real.log_lt_log_iff hn0 hN0]
    exact_mod_cast Iff.rfl
  simp only [he]

/-- The complex weights may depend arbitrarily on the modulus as long as their norms are at most one. -/
theorem weighted_cut_diff_tendsto (f : ℕ → ℕ → ℂ) (hf : ∀ N n, ‖f N n‖ ≤ 1) :
    Tendsto (fun N : ℕ =>
      (∑' n, if 2*n < N then (atomMass N n : ℂ) * f N n else 0) -
        (∑' n, if n < N then (atomMass N n : ℂ) * f N n else 0)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun N => weighted_cut_diff_le N (f N) (hf N))
  simpa only [sub_self] using full_sample_tendsto.sub half_sample_tendsto

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.weighted_cut_diff_le
#print axioms LiLiuRemoteMoment.full_sample_tendsto
#print axioms LiLiuRemoteMoment.weighted_cut_diff_tendsto

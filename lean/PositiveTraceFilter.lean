import SymmetricTraceTools
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open Filter Finset Matrix
open scoped Topology BigOperators

namespace LiLiuTraceFilter

/-- A quartic lower bound for the strict-positive indicator on the whole real line. -/
def quartic (z : ℝ) : ℝ := z * (z+1)^2 * (3-2*z)/4

theorem quartic_le_indicator (z : ℝ) : quartic z ≤ if 0 < z then 1 else 0 := by
  by_cases h : 0 < z
  · rw [ite_eq_left h]
    have e : 1 - quartic z = (z-1)^2 * (2*z^2+5*z+4)/4 := by unfold quartic; ring
    have he : 0 ≤ (z-1)^2 * (2*z^2+5*z+4)/4 := by positivity
    linarith
  · rw [ite_eq_right h]
    unfold quartic
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h)
        (sq_nonneg _)) (by linarith)) (by norm_num)

private theorem sum_indicator {n : ℕ} (v : Fin n → ℝ) :
    (∑ i, (if 0 < v i then 1 else 0 : ℝ)) =
      ((univ.filter (fun i => 0 < v i)).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp

theorem count_of_minorant {n k : ℕ} (v f : Fin n → ℝ)
    (hb : ∀ i, f i ≤ if 0 < v i then 1 else 0)
    (hs : (k : ℝ) - 1 < ∑ i, f i) :
    k ≤ (univ.filter (fun i => 0 < v i)).card := by
  have h := Finset.sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_indicator] at h
  by_contra! hlt
  have : (univ.filter (fun i => 0 < v i)).card + 1 ≤ k := hlt
  exact (not_lt_of_ge (by exact_mod_cast this : ((univ.filter (fun i => 0 < v i)).card : ℝ) + 1 ≤ k))
    (by linarith)

/-- After positive rescaling, four ordinary matrix traces can certify a positive index. -/
theorem count_of_four_traces {n k : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    {h : ℝ} (hh : 0 < h)
    (hs : 4*h^4*((k : ℝ)-1) < 3*h^3*(B^1).trace + 4*h^2*(B^2).trace -
      h*(B^3).trace - 2*(B^4).trace) :
    k ≤ (univ.filter (fun i => 0 < hB.eigenvalues i)).card := by
  apply count_of_minorant hB.eigenvalues (fun i => quartic (hB.eigenvalues i/h))
  · intro i
    simpa [div_pos_iff_of_pos_right hh] using quartic_le_indicator (hB.eigenvalues i/h)
  · simp_rw [LiLiuPositiveRank.trace_pow_eq_sum_eigenvalues hB] at hs
    have iden : 4*h^4*(∑ i, quartic (hB.eigenvalues i/h)) =
        3*h^3*(∑ i, hB.eigenvalues i^1) + 4*h^2*(∑ i, hB.eigenvalues i^2) -
        h*(∑ i, hB.eigenvalues i^3) - 2*(∑ i, hB.eigenvalues i^4) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold quartic
      field_simp [hh.ne']
      ring
    rw [← iden] at hs
    exact lt_of_mul_lt_mul_left hs (by positivity)

/-- A rational lower bound whose error vanishes even at an exact zero eigenvalue. -/
def score (m : ℕ) (z : ℝ) : ℝ := (1 - (1-z)^m)/(1 + (1-z)^m)^2

theorem score_le_indicator (m : ℕ) {z : ℝ} (hz : z ≤ 1) :
    score m z ≤ if 0 < z then 1 else 0 := by
  unfold score
  have hpow := pow_nonneg (sub_nonneg.mpr hz) m
  by_cases h : 0 < z
  · rw [ite_eq_left h, div_le_iff₀ (by positivity), one_mul]
    nlinarith [sq_nonneg ((1-z)^m)]
  · rw [ite_eq_right h]
    have hp : 1 ≤ (1-z)^m := one_le_pow₀ (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem tendsto_score {z : ℝ} (hz : z ≤ 1) :
    Tendsto (fun m => score m z) atTop (𝓝 (if 0 < z then 1 else 0)) := by
  rcases lt_trichotomy 0 z with h | h | h
  · rw [ite_eq_left h]
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hz)
      (show 1-z < 1 by linarith)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hp).div
      ((tendsto_const_nhds (x := (1 : ℝ)) |>.add hp).pow 2) (by norm_num)
    simpa [score, Pi.div_def] using hlim
  · subst z
    simp [score]
  · rw [ite_eq_right (not_lt_of_ge h.le)]
    let a := 1-z
    have ha : 1 < a := by dsimp [a]; linarith
    have hap : 0 < a := by linarith
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hap.le)
      (inv_lt_one_of_one_lt₀ ha)
    have ht := ((hp.pow 2).sub hp).div ((hp.add (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
      (by norm_num)
    have heq (m : ℕ) : score m z = ((a⁻¹^m)^2-a⁻¹^m)/(a⁻¹^m+1)^2 := by
      change (1-a^m)/(1+a^m)^2 = _
      rw [inv_pow]
      have p : 0 < a^m := pow_pos hap _
      field_simp
    simpa [heq, Pi.div_def] using ht

/-- An integer positive-index test with a single scalar inequality, on the original matrix.
The exponent may depend on the actual finite data. Only an upper spectral bound is needed. -/
theorem count_iff_exists_score {n k : ℕ} (v : Fin n → ℝ) {H : ℝ}
    (hH : 0 < H) (hv : ∀ i, v i ≤ H) :
    k ≤ (univ.filter (fun i => 0 < v i)).card ↔
      ∃ m : ℕ, (k : ℝ)-1 < ∑ i, score m (v i/H) := by
  classical
  have hz (i) : v i/H ≤ 1 := (div_le_one hH).mpr (hv i)
  have hsign (i) : 0 < v i/H ↔ 0 < v i := div_pos_iff_of_pos_right hH
  constructor
  · intro hk
    have hlim := tendsto_finsetSum univ (fun i _ => tendsto_score (hz i))
    simp_rw [hsign] at hlim
    rw [sum_indicator] at hlim
    have hcount : (k : ℝ) ≤ ((univ.filter (fun i => 0 < v i)).card : ℝ) := by exact_mod_cast hk
    exact (hlim.eventually_const_lt (by linarith)).exists
  · rintro ⟨m, hm⟩
    apply count_of_minorant v _ _ hm
    intro i
    simpa only [hsign] using score_le_indicator m (hz i)

end LiLiuTraceFilter

#print axioms LiLiuTraceFilter.count_of_four_traces
#print axioms LiLiuTraceFilter.count_iff_exists_score

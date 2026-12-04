import RemoteLowPrimePowerWeight

noncomputable section
open Finset ConditionalGoldbach LiLiuRemoteReflection LiLiuRemoteShortGram

namespace LiLiuRemoteSelberg

theorem short_nonprime_gram_le {N X : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (hX : 1 ≤ X) (S : Finset ℕ) (hSX : S ⊆ Icc 1 X)
    (hS : ∀ n ∈ S, ¬n.Prime ∧ 2*n < N) (b : ℕ → ℂ)
    (hb : ∀ n ∈ S, ‖b n‖ ≤ lowAmplitude n) :
    ‖oddSample (fun χ : Character N => ∑ n ∈ S, b n * χ n)‖^2 ≤ 16 * Real.log X := by
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < n := (mem_Icc.mp (hSX hn)).1
  have hgram : ‖oddSample (fun χ : Character N => ∑ n ∈ S, b n * χ n)‖^2 =
      ∑ n ∈ S.filter (fun n => n.Coprime N), ‖b n‖^2 := by
    rw [oddSample_norm_sq]
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.conj_mul']
    simpa only [mul_comm (starRingEnd ℂ _)] using
      odd_character_short_gram N he hN S (fun n hn => ⟨hpos n hn, (hS n hn).2⟩) b b
  have hweight (n : ℕ) (hn : n ∈ S) : lowAmplitude n ≤ 2 := by
    have hp : (0 : ℝ) < n := by exact_mod_cast hpos n hn
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr
    have hlog := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1/2)
    rw [← Real.sqrt_eq_rpow] at hlog
    linarith only [hlog, (ArithmeticFunction.vonMangoldt_le_log (n := n))]
  have hsub : S ⊆ (Icc 1 X).filter (fun n => ¬n.Prime) :=
    fun n hn => mem_filter.mpr ⟨hSX hn, (hS n hn).1⟩
  rw [hgram]
  calc
    _ ≤ ∑ n ∈ S, ‖b n‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)
    _ ≤ ∑ n ∈ S, 2 * lowAmplitude n := by
      apply sum_le_sum
      intro n hn
      rw [sq]
      exact mul_le_mul ((hb n hn).trans (hweight n hn)) (hb n hn) (norm_nonneg _) (by norm_num)
    _ = 2 * ∑ n ∈ S, lowAmplitude n := (mul_sum ..).symm
    _ ≤ _ := by
      have hm := (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => lowAmplitude_nonneg n)).trans
        (low_prime_power_weight_le_log X hX)
      linarith only [hm]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_nonprime_gram_le

import RemoteNonPrimeColumns
import RemotePrimePairEnergy

noncomputable section
open Finset Filter ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

private theorem nonPrime_sum_range {K : ℕ} (b : ℕ → ℂ) (hzero : b 0 = 0) :
    (∑ n ∈ (range (K+1)).filter (fun n => ¬n.Prime), b n) =
      ∑ n ∈ (Icc 1 K).filter (fun n => ¬n.Prime), b n := by
  symm
  apply sum_subset
  · intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2), hp⟩
  · intro n hn h
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    have hmax := mem_range.mp hn
    by_cases h0 : n=0
    · simpa only [h0] using hzero
    · exact (h (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp⟩)).elim

/-- At fixed cutoff exponent, retaining only primes incurs an o(log N) error
in each odd-character sample, uniformly on the closed right half-plane. -/
theorem eventually_long_sub_prime_sample {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ s : ℂ, 0 ≤ s.re →
      ‖oddSample (longSample N D s) - oddSample (primeLongSample N D s)‖ ≤ ε * Real.log N := by
  filter_upwards [eventually_nonPrime_column hD hε, eventually_ge_atTop (2:ℕ)] with N hcol hN
  intro inst he s hs
  let X := Real.exp (D*Real.log N)
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hK : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr hX.le
  have hlog : Real.log (⌊X⌋₊:ℝ) ≤ D * Real.log N := by
    simpa only [X,Real.log_exp] using
      Real.log_le_log (by exact_mod_cast hK : (0:ℝ)<⌊X⌋₊) (Nat.floor_le (by positivity : 0 ≤ X))
  have hid (χ : Character N) :
      (∑ n ∈ (range (⌊X⌋₊+1)).filter (fun n => ¬n.Prime), longColumnCoeff X s n*χ n) =
        ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => ¬n.Prime), longColumnCoeff X s n*χ n :=
    nonPrime_sum_range _ (by simp [longColumnCoeff,mangoldt])
  rw [long_sub_prime_oddSample, norm_neg]
  change ‖oddSample (fun χ : Character N =>
    ∑ n ∈ (range (⌊X⌋₊+1)).filter (fun n => ¬n.Prime), longColumnCoeff X s n*χ n)‖ ≤ _
  simp_rw [hid]
  exact hcol inst he _ hK hlog _ (fun n _ => longColumnCoeff_norm_le hX hs n)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_long_sub_prime_sample

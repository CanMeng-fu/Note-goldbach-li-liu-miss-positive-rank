import RemoteSelbergBandAbel
import RemoteSelbergBandWeight
import ConditionalGoldbach.Proofs.CharacterEulerBounds
import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

noncomputable section
open Complex Finset Set MeasureTheory ConditionalGoldbach

namespace LiLiuRemoteSelberg

def bandPrimes (N : ℕ) (A B : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n => n.Prime ∧ n.Coprime N)

def primeBand (N : ℕ) (A B : ℝ) (w : ℂ) : ℂ :=
  ∑ n ∈ bandPrimes N A B, bandWeight w n * (Real.log n : ℂ)

private theorem mask_loss {N : ℕ} (hn : 0 < N) {A B : ℝ} (ha : 2 ≤ A) (hab : A ≤ B)
    {w : ℂ} (hw : 0 ≤ w.re) :
    ‖primeBand N A B w - ∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, bandWeight w n * primeLog n‖ ≤
      (Real.log B/A)*Real.log N := by
  classical
  let T := (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime
  let F (n : ℕ) := bandWeight w n * (Real.log n:ℂ)
  let U := T.filter (fun n => ¬ n.Coprime N)
  have heq : (∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, bandWeight w n * primeLog n) = ∑ n ∈ T, F n := by
    simp [T,F,primeLog,sum_filter,mul_ite]
  have hpart : primeBand N A B w + ∑ n ∈ U, F n = ∑ n ∈ T, F n := by
    simpa only [primeBand,bandPrimes,U,T,F,filter_filter] using
      sum_filter_add_sum_filter_not T (fun n => n.Coprime N) F
  have hex : primeBand N A B w - ∑ n ∈ T, F n = -(∑ n ∈ U, F n) := by rw [←hpart]; abel
  rw [heq,hex,norm_neg]
  have hs (n : ℕ) (h : n ∈ U) : n ∈ N.primeFactors ∧ A < n ∧ (n:ℝ) ≤ B := by
    obtain ⟨ht, hcop⟩ := mem_filter.mp h
    obtain ⟨hi, hp⟩ := mem_filter.mp ht
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ioc.mp hi
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, not_not.mp (hcop ∘ hp.coprime_iff_not_dvd.mpr), hn.ne'⟩,
      (Nat.floor_lt (by linarith)).mp hi₁, (Nat.le_floor_iff (by linarith)).mp hi₂⟩
  have hA : 0 < A := by linarith
  have hB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ U, (Real.log B/A)*Real.log n := by
      apply sum_le_sum
      intro n h
      obtain ⟨_,h₁,h₂⟩ := hs n h
      have hw' := bandWeight_norm_le hw (by linarith : 1 ≤ (n:ℝ)) h₂
      have hf : ‖bandWeight w n‖ ≤ Real.log B/A := (le_div_iff₀ hA).mpr
        ((mul_le_mul_of_nonneg_left h₁.le (norm_nonneg _)).trans hw')
      simp only [F,norm_mul,norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
      exact mul_le_mul_of_nonneg_right hf (Real.log_natCast_nonneg n)
    _ = (Real.log B/A)*∑ n ∈ U, Real.log n := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hB hA.le)
      exact (sum_le_sum_of_subset_of_nonneg (fun n h => (hs n h).1)
        (fun n _ _ => Real.log_natCast_nonneg n)).trans (sum_log_primeFactors_le_log N hn)

theorem primeBand_error :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℝ, 0 < d ∧ ∀ {N : ℕ}, 0 < N → ∀ {A B : ℝ}, 2 ≤ A → A ≤ B →
      ∀ {w : ℂ}, 0 ≤ w.re →
      ‖primeBand N A B w - ∫ t in A..B, bandWeight w t‖ ≤ (Real.log B/A)*Real.log N +
        C*Real.exp (-d*Real.sqrt (Real.log A)) *
          (2*Real.log B + (1+(1+‖w‖)*Real.log B)*Real.log (B/A)) := by
  obtain ⟨C,hC,d,hd,hp⟩ := AnalyticNumberTheory.PrimeDistribution.abs_theta_sub_id_le_exp
  refine ⟨C,hC,d,hd,?_⟩
  intro N hn A B ha hab w hw
  have hA : 0 < A := by linarith
  have hθ (t : ℝ) (ht : t ∈ Set.Icc A B) : |Chebyshev.theta t-t| ≤
      (C*Real.exp (-d*Real.sqrt (Real.log A)))*t := by
    apply (hp t (ha.trans ht.1)).trans
    rw [mul_right_comm C (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (hA.le.trans ht.1))
    apply Real.exp_le_exp.mpr
    have hroot := Real.sqrt_le_sqrt (Real.log_le_log hA ht.1)
    nlinarith only [mul_le_mul_of_nonneg_left hroot hd.le]
  have hh := band_prime_abel hA hab (by positivity) _ _
    (fun t ht => bandWeight_hasDerivAt w (hA.trans_le ht.1))
    (bandWeightDeriv_continuousOn w hA) hθ (fun t ht => bandWeight_norm_le hw (by linarith [ht.1]) ht.2)
    (fun t ht => bandWeightDeriv_norm_le hw (by linarith [ht.1]) ht.2)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (mask_loss hn ha hab hw) hh)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.primeBand_error

import Mathlib

namespace LiLiuPositiveRank

open Finset ArithmeticFunction Filter

/-- Higher prime powers in the reflected pair cost uniformly in the weight.
The weight bound B may grow with the modulus or with the test dimension. -/
theorem reflected_prime_power_error (N : ℕ) (hN : 1 ≤ N) (W : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hW : ∀ m ∈ Ico 1 N, W m ≤ B) :
    (∑ m ∈ (Ico 1 N).filter (fun n => ¬(n.Prime ∧ (N - n).Prime)),
      W m * vonMangoldt m * vonMangoldt (N - m)) ≤
      4 * B * Real.sqrt N * (Real.log N) ^ 2 := by
  classical
  let P : ℕ → ℝ := fun n => if n.Prime then 0 else vonMangoldt n
  let L := Real.log N
  have hLog : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hN)
  have hΛ {n : ℕ} (hn : n ≤ N) : vonMangoldt n ≤ L := by
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa [L] using hLog
    · exact vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hn') (by exact_mod_cast hn))
  have hP : ∀ n, 0 ≤ P n := fun n => by
    dsimp [P]
    split <;> positivity
  have hPsum : (∑ n ∈ Ico 1 N, P n) ≤ 2 * Real.sqrt N * L := by
    calc
      (∑ n ∈ Ico 1 N, P n) ≤ ∑ n ∈ Ioc 0 N, P n := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [mem_Ico, mem_Ioc] at hn ⊢
          omega
        · exact fun n _ _ => hP n
      _ = Chebyshev.psi N - Chebyshev.theta N := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
        apply sum_congr rfl
        intro n _
        by_cases hn : n.Prime <;> simp [P, hn]
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)
  have hflip : (∑ n ∈ Ico 1 N, P (N - n)) = ∑ n ∈ Ico 1 N, P n := by
    simpa using (sum_Ico_reflect P 1 (m := N) (n := N) (by omega))
  calc
    _ ≤ ∑ m ∈ Ico 1 N, B * L * (P m + P (N - m)) := by
      rw [sum_filter]
      apply sum_le_sum
      intro m hm
      have hmN := (mem_Ico.mp hm).2.le
      have hp := hW m hm
      have hmn := vonMangoldt_nonneg (n := m)
      have hnn := vonMangoldt_nonneg (n := N - m)
      by_cases hprime : m.Prime ∧ (N - m).Prime
      · simp only [hprime]
        positivity
      · simp only [hprime]
        apply le_trans (show W m * vonMangoldt m * vonMangoldt (N - m) ≤
          B * vonMangoldt m * vonMangoldt (N - m) by gcongr)
        by_cases hmP : m.Prime
        · have hnP : ¬ (N - m).Prime := fun h => hprime ⟨hmP, h⟩
          simp only [P, hmP, ite_true, hnP, ite_false, zero_add]
          gcongr
          exact hΛ hmN
        · have hCost : B * vonMangoldt m * vonMangoldt (N - m) ≤
              B * L * vonMangoldt m := by
            rw [mul_right_comm B]
            gcongr
            exact hΛ (Nat.sub_le _ _)
          apply hCost.trans
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hLog)
          simpa [P, hmP] using le_add_of_nonneg_right (b := P (N - m)) (a := vonMangoldt m) (hP _)
    _ = B * L * ((∑ n ∈ Ico 1 N, P n) + ∑ n ∈ Ico 1 N, P n) := by
      rw [← mul_sum, sum_add_distrib, hflip]
    _ ≤ _ := by
      calc
        _ ≤ B * L * (2 * Real.sqrt N * L + 2 * Real.sqrt N * L) := by
          gcongr
        _ = _ := by dsimp [L]; ring


/-- A central window of small true-prime mass forces a large residual. The
cutoff P includes both ends of the reflected pair. An optional coprimality
indicator can be included in W. -/
theorem residual_lower_of_small_central_mass (N : ℕ) (hN : 1 ≤ N)
    (P : ℕ → Prop) [DecidablePred P] (W : ℕ → ℝ) (B σ : ℝ) (hB : 0 ≤ B)
    (hW : ∀ m ∈ Ico 1 N, W m ≤ B)
    (hsupp : ∀ m ∈ Ico 1 N, ¬ P m → W m = 0)
    (hMass : B * (∑ m ∈ (Ico 1 N).filter P,
      (if m.Prime then Real.log m else 0) *
      (if (N-m).Prime then Real.log (N-m : ℕ) else 0)) ≤ σ * N / 4)
    (hPower : 4 * B * Real.sqrt N * (Real.log N) ^ 2 ≤ σ * N / 4) :
    σ / 2 ≤ σ - (∑ m ∈ Ico 1 N, W m * vonMangoldt m * vonMangoldt (N-m)) / N := by
  classical
  let I := Ico 1 N
  let good := fun m => m.Prime ∧ (N-m).Prime
  let f := fun m => W m * vonMangoldt m * vonMangoldt (N-m)
  let θ := fun (n : ℕ) => if n.Prime then Real.log n else 0
  have hgood : (∑ m ∈ I.filter good, f m) ≤ B * ∑ m ∈ I.filter P, θ m * θ (N-m) := by
    rw [mul_sum, sum_filter, sum_filter]
    apply sum_le_sum
    intro m hm
    by_cases hp : good m
    · obtain ⟨hmP, hnP⟩ := hp
      by_cases hPm : P m
      · simp only [hmP, hnP, and_self, ite_true, hPm, θ, f,
          vonMangoldt_apply_prime hmP, vonMangoldt_apply_prime hnP]
        rw [← mul_assoc]
        gcongr
        exact hW m hm
      · simp [hmP, hnP, hPm, f, hsupp m hm hPm]
    · rw [ite_eq_right hp]
      by_cases hPm : P m
      · rw [ite_eq_left hPm]
        have θpos (n : ℕ) : 0 ≤ θ n := by
          dsimp [θ]
          split_ifs with hn
          · exact Real.log_nonneg (by exact_mod_cast hn.one_le)
          · exact le_rfl
        exact mul_nonneg hB (mul_nonneg (θpos m) (θpos _))
      · simp [hPm]
  have hbad : (∑ m ∈ I.filter (fun m => ¬good m), f m) ≤ σ * N / 4 :=
    (reflected_prime_power_error N hN W B hB hW).trans hPower
  have htotal := add_le_add (hgood.trans hMass) hbad
  rw [sum_filter_add_sum_filter_not] at htotal
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hhalf : (∑ m ∈ I, f m) / N ≤ σ / 2 := (div_le_iff₀ hNr).2 (by linarith)
  change σ / 2 ≤ σ - (∑ m ∈ I, f m) / N
  linarith

/-- The power error is eventually inside a quarter of any fixed positive lower
bound for the singular series, with k chosen exactly as in the frozen task. -/
theorem eventual_power_budget (A σ₀ : ℝ) (hA : 0 < A) (hσ₀ : 0 < σ₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let k := max 1 ⌊(Real.log N)^2⌋₊
      4 * (8 * (k : ℝ) / A) * Real.sqrt N * (Real.log N)^2 ≤ σ₀ * N / 4 := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (by norm_num : (0 : ℝ) < 1/2)).bound (show 0 < A * σ₀ / 128 by positivity)
  have hNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hNat, hlog] with N hN hL
  change 1 ≤ Real.log (N : ℝ) at hL
  have hfour : Real.log (N : ℝ) ^ 4 ≤ (A * σ₀ / 128) * Real.sqrt N := by
    simpa only [Function.comp_apply, Real.rpow_ofNat, ← Real.sqrt_eq_rpow,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.log (N:ℝ)^4),
      abs_of_nonneg (Real.sqrt_nonneg _)] using hN
  have hk : ((max 1 ⌊(Real.log N)^2⌋₊ : ℕ) : ℝ) ≤ (Real.log N)^2 := by
    rw [Nat.cast_max, max_le_iff]
    exact ⟨by push_cast; nlinarith, Nat.floor_le (sq_nonneg _)⟩
  dsimp only
  calc
    _ ≤ 4 * (8 * (Real.log N)^2 / A) * Real.sqrt N * (Real.log N)^2 := by gcongr
    _ = (32 / A) * Real.sqrt N * (Real.log N)^4 := by ring
    _ ≤ (32 / A) * Real.sqrt N * ((A * σ₀ / 128) * Real.sqrt N) := by gcongr
    _ = σ₀ * N / 4 := by
      have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)
      field_simp
      nlinarith [congrArg (fun z : ℝ => A * σ₀ * z) hs]

end LiLiuPositiveRank

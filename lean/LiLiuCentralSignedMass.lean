import LiLiuCentralGrid

namespace LiLiuPositiveRank

open Finset MeasureTheory ArithmeticFunction Filter

noncomputable def centralMangoldtMass (N : ℕ) : ℝ :=
  (∑ m ∈ (Ico 1 N).filter (fun m : ℕ => (m : ℝ)/N ∈ Set.Icc (3/8 : ℝ) (5/8)),
    vonMangoldt m * vonMangoldt (N-m)) / N

/-- The central small-mass hypothesis also bounds the full reflected
von Mangoldt mass on the window, including prime powers. -/
theorem eventually_centralMangoldtMass :
    let A := ∫ u : ℝ, mirrorProfile u ^ 2
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ A * singularSeries N / (32 * k) →
      centralMangoldtMass N ≤ A * singularSeries N / (16 * k) := by
  intro A
  have hA : 0 < A := mirror_mass_pos
  obtain ⟨σ₀, h₀, hfloor⟩ := frozen_product_and_floor.2
  filter_upwards [eventual_power_budget A σ₀ hA h₀, eventually_ge_atTop (1 : ℕ)]
    with N hp hN
  intro k hm
  let P := fun m : ℕ => (m : ℝ)/N ∈ Set.Icc (3/8 : ℝ) (5/8)
  let W : ℕ → ℝ := fun m => if P m then 1 else 0
  let s := A * singularSeries N / (8*(k : ℝ))
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hsmall : (1 : ℝ) * (∑ m ∈ (Ico 1 N).filter P,
      (if m.Prime then Real.log m else 0) *
      (if (N-m).Prime then Real.log (N-m : ℕ) else 0)) ≤ s*N/4 := by
    unfold trueCentralMass at hm
    have hu := (div_le_iff₀ hNr).mp hm
    rw [one_mul]
    apply hu.trans_eq
    dsimp [s]
    ring
  have hbudget : 4 * (8*k/A) * Real.sqrt N * (Real.log N)^2 ≤ singularSeries N * N / 4 :=
    hp.trans (by gcongr; exact hfloor N)
  have hback : 0 < A/(8*(k : ℝ)) := by positivity
  have hpow : 4 * 1 * Real.sqrt N * (Real.log N)^2 ≤ s*N/4 := by
    have hmul := mul_le_mul_of_nonneg_left hbudget hback.le
    dsimp only [s]
    convert hmul using 1 <;> field_simp
  have hres := residual_lower_of_small_central_mass N hN P W 1 s (by norm_num)
    (fun _ _ => by dsimp [W]; split <;> norm_num) (fun _ _ h => by simp [W,h]) hsmall hpow
  have hsum : (∑ m ∈ Ico 1 N, W m * vonMangoldt m * vonMangoldt (N-m)) / N =
      centralMangoldtMass N := by
    unfold centralMangoldtMass
    rw [Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    by_cases hh : P m <;> simp [W, P] at hh ⊢
  rw [hsum] at hres
  have he : s/2 = A*singularSeries N/(16*(k : ℝ)) := by dsimp [s]; ring
  rw [← he]
  linarith

set_option maxHeartbeats 600000 in
theorem reflectedForm_le_window_mass {N : ℕ} {f : ℝ → ℝ} {σ B : ℝ} (hσ : 0 ≤ σ)
    (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Set.Icc (3/8 : ℝ) (5/8))
    (hB : 0 ≤ B) (hsup : ∀ u, f u^2 ≤ B) :
    reflectedForm N σ f ≤ σ * (∫ u : ℝ, f u^2) + B * centralMangoldtMass N := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hi : Integrable (fun u => f u^2) := (hf.continuous.pow 2).integrable_of_hasCompactSupport
    (by simpa [sq] using hc.mul_right (f' := f))
  have hi' : Integrable (fun u : ℝ => f u * f (1-u)) :=
    (hf.continuous.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hc.mul_right (f' := fun u => f (1-u)))
  have hcvg : (∫ u : ℝ, f u * f (1-u)) ≤ ∫ u : ℝ, f u^2 := by
    have href : Integrable (fun u : ℝ => f (1-u)^2) := hi.comp_sub_left 1
    have h : (∫ u : ℝ, 2*(f u*f (1-u))) ≤ (∫ u : ℝ, f u^2 + f (1-u)^2) := by
      apply integral_mono (hi'.const_mul 2) (hi.add href)
      intro u
      change 2*(f u*f (1-u)) ≤ f u^2 + f (1-u)^2
      nlinarith only [sq_nonneg (f u-f (1-u))]
    rw [integral_const_mul, integral_add hi href,
      integral_sub_left_eq_self (fun u : ℝ => f u^2) volume 1] at h
    linarith
  let P := fun m : ℕ => (m : ℝ)/N ∈ Set.Icc (3/8 : ℝ) (5/8)
  let w := fun m : ℕ => vonMangoldt m * vonMangoldt (N-m)
  let S := ∑ m ∈ (Ico 1 N).filter (fun m => Nat.Coprime m N),
    w m * f ((m : ℝ)/N) * f (((N-m : ℕ) : ℝ)/N)
  have hsum : -S ≤ B * (∑ m ∈ (Ico 1 N).filter P, w m) := by
    dsimp [S]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    change -(if Nat.Coprime m N then w m * f ((m : ℝ)/N) * f (((N-m : ℕ) : ℝ)/N) else 0)
      ≤ B * (if P m then w m else 0)
    have hw : 0 ≤ w m := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    split_ifs with hc' hp hp
    · have hb : -(f ((m : ℝ)/N)*f (((N-m : ℕ) : ℝ)/N)) ≤ B := by
        nlinarith only [hsup ((m : ℝ)/N), hsup (((N-m : ℕ) : ℝ)/N),
          sq_nonneg (f ((m : ℝ)/N)+f (((N-m : ℕ) : ℝ)/N))]
      nlinarith only [mul_le_mul_of_nonneg_left hb hw]
    · have hz : f ((m : ℝ)/N) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hs h))
      simp [hz]
    · simpa only [neg_zero] using mul_nonneg hB hw
    · simp
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [neg_div, mul_div_assoc] at hdiv
  change -(S/N) ≤ B * centralMangoldtMass N at hdiv
  change σ*(∫ u : ℝ, f u*f (1-u)) - S/N ≤ _
  linarith only [mul_le_mul_of_nonneg_left hcvg hσ, hdiv]

end LiLiuPositiveRank

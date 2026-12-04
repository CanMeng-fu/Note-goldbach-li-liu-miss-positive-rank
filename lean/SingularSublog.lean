import LiLiuFrozenConstants

namespace LiLiuPositiveRank

open Filter Finset

/-- The factors indexed by odd primes grow at most like the square root of
their number. Ordering the primes gives gaps of at least two. -/
private theorem odd_factor_product_sq (S : Finset ℕ)
    (good : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤ 4 * (S.card : ℝ) + 1 := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hmax ih =>
    have hp := good p (mem_insert_self _ _)
    have hS (q : ℕ) (hq : q ∈ S) := good q (mem_insert_of_mem hq)
    have hnot : p ∉ S := fun h => (lt_irrefl p) (hmax p h)
    have cardBound : S.card ≤ p / 2 - 1 := by
      have inj : (↑S : Set ℕ).InjOn (fun q => q / 2 - 1) := by
        intro a ha b hb hab
        obtain ⟨i, hi⟩ := (hS a ha).1.odd_of_ne_two (by have := (hS a ha).2; omega)
        obtain ⟨j, hj⟩ := (hS b hb).1.odd_of_ne_two (by have := (hS b hb).2; omega)
        have ha' := (hS a ha).2
        have hb' := (hS b hb).2
        dsimp at hab
        omega
      have into : Set.MapsTo (fun q : ℕ => q / 2 - 1) (↑S : Set ℕ)
          (↑(range (p / 2 - 1)) : Set ℕ) := by
        intro q hq
        apply mem_range.mpr
        change q / 2 - 1 < p / 2 - 1
        have hlt := hmax q hq
        have hpos := (hS q hq).2
        obtain ⟨i, hi⟩ := (hS q hq).1.odd_of_ne_two (by omega)
        obtain ⟨j, hj⟩ := hp.1.odd_of_ne_two (by have := hp.2; omega)
        omega
      simpa using card_le_card_of_injOn _ into inj
    have hgap : 2 * S.card + 3 ≤ p := by
      obtain ⟨j, hj⟩ := hp.1.odd_of_ne_two (by have := hp.2; omega)
      have := hp.2
      omega
    let z : ℝ := S.card
    have hz : 0 ≤ z := Nat.cast_nonneg _
    have hpr : 2 * z + 3 ≤ (p : ℝ) := by dsimp [z]; exact_mod_cast hgap
    have ratio : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (2*z+2) / (2*z+1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith only [hpr]
    have hstep : ((2*z+2) / (2*z+1))^2 * (4*z+1) ≤ 4*z+5 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only
    rw [prod_insert hnot, mul_pow, card_insert_of_notMem hnot, Nat.cast_add_one]
    refine (mul_le_mul (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ratio 2)
      (ih hS) (sq_nonneg _) (sq_nonneg _)).trans ?_
    change ((2*z+2) / (2*z+1))^2 * (4*z+1) ≤ 4*(z+1)+1
    linarith only [hstep]

private theorem primeFactors_card_log_bound (N : ℕ) (hN : 0 < N) :
    (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
  have h : (2 : ℕ) ^ N.primeFactors.card ≤ N := calc
    _ = ∏ _p ∈ N.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ N.primeFactors, p := prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have h' : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) h'

/-- The frozen Goldbach singular series grows more slowly than `log N`.
This elementary estimate only uses the spacing and product of the prime divisors. -/
theorem singularSeries_sublog (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, singularSeries N ≤ ε * Real.log N := by
  let C : ℝ := 2 * ∏' p : ℕ, twinFactor p
  let A : ℝ := C^2 * (4 / Real.log 2 + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hL.eventually_ge_atTop 1,
    hL.eventually_ge_atTop (A/ε^2)] with N hN hlog hlarge
  change 1 ≤ Real.log (N : ℝ) at hlog
  change A / ε^2 ≤ Real.log (N : ℝ) at hlarge
  let S := N.primeFactors.filter (2 < ·)
  have hgood (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2 < p :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hcard : (S.card : ℝ) ≤ Real.log N / Real.log 2 := by
    apply (le_div_iff₀ hlog2).2
    have hle : (S.card : ℝ) ≤ (N.primeFactors.card : ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    exact (mul_le_mul_of_nonneg_right hle hlog2.le).trans (primeFactors_card_log_bound N hN)
  have hbound : singularSeries N ^ 2 ≤ A * Real.log N := by
    change (C * ∏ p ∈ S, ((p : ℝ)-1)/((p : ℝ)-2))^2 ≤ _
    rw [mul_pow]
    calc
      _ ≤ C^2 * (4*(S.card : ℝ)+1) :=
        mul_le_mul_of_nonneg_left (odd_factor_product_sq S hgood) (sq_nonneg _)
      _ ≤ C^2 * ((4 / Real.log 2 + 1) * Real.log N) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc
          _ ≤ 4 * (Real.log N / Real.log 2) + Real.log N := by linarith only [hcard, hlog]
          _ = _ := by ring
      _ = A * Real.log N := by dsimp [A]; ring
  have hcoef := (div_le_iff₀ (sq_pos_of_pos ep)).1 hlarge
  have hl0 : 0 ≤ Real.log (N : ℝ) := by linarith only [hlog]
  have hsq : singularSeries N ^ 2 ≤ (ε * Real.log N)^2 :=
    hbound.trans (by nlinarith only [mul_le_mul_of_nonneg_right hcoef hl0])
  exact le_of_sq_le_sq hsq (mul_nonneg ep.le hl0)

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.singularSeries_sublog

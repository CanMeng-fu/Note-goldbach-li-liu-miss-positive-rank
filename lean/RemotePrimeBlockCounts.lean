import ThetaShortIntervals

open Finset Filter

namespace LiLiuRemoteSelberg

/-- The primes in the half-open real interval `(a,b]`. -/
noncomputable def primeBlock (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

theorem mem_primeBlock_iff {a b : ℝ} (ha : 0 ≤ a) {p : ℕ} :
    p ∈ primeBlock a b ↔ a < (p : ℝ) ∧ (p : ℝ) ≤ b ∧ p.Prime := by
  simp only [primeBlock, mem_filter, mem_Ioc, Nat.floor_lt ha]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hp⟩
    exact ⟨h₁, (Nat.le_floor_iff' hp.ne_zero).mp h₂, hp⟩
  · rintro ⟨h₁, h₂, hp⟩
    exact ⟨⟨h₁, Nat.le_floor h₂⟩, hp⟩

theorem eventually_primeBlock_card :
    ∀ᶠ Y : ℕ in atTop, ∀ a b : ℝ, (Y : ℝ) / 4 ≤ a → b ≤ 3 * (Y : ℝ) / 4 →
      (Y : ℝ) / (200 * ((max 1 ⌊(Real.log (Y : ℝ)) ^ 2⌋₊ : ℕ) : ℝ)) ≤ b - a →
        (b - a) / (2 * Real.log Y) ≤ ((primeBlock a b).card : ℝ) := by
  filter_upwards [LiLiuThetaShortIntervals.central_short_theta_mass,
    eventually_ge_atTop (2 : ℕ)] with Y hθ hY
  intro a b ha hb hlen
  have hYr : 1 < (Y : ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have ha₀ : 0 ≤ a := by linarith
  have hab : a ≤ b := by
    have hn : 0 ≤ (Y : ℝ) / (200 * ((max 1 ⌊(Real.log (Y : ℝ)) ^ 2⌋₊ : ℕ) : ℝ)) :=
      by positivity
    linarith
  have hmass := hθ a b ha hb hlen
  have hsum : Chebyshev.theta b - Chebyshev.theta a =
      ∑ p ∈ primeBlock a b, Real.log (p : ℝ) := by
    simp only [Chebyshev.theta, primeBlock, Finset.sum_filter]
    have heq := Finset.sum_Ioc_consecutive
      (fun p : ℕ => if p.Prime then Real.log (p : ℝ) else 0)
      (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hab)
    linarith only [heq]
  have hle : ∑ p ∈ primeBlock a b, Real.log (p : ℝ) ≤
      ∑ _p ∈ primeBlock a b, Real.log (Y : ℝ) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨_, hpB, hprime⟩ := (mem_primeBlock_iff ha₀).mp hp
    exact Real.log_le_log (by exact_mod_cast hprime.pos) (by linarith)
  rw [hsum] at hmass
  simp only [sum_const, nsmul_eq_mul] at hle
  apply (div_le_iff₀ (mul_pos (by norm_num) (Real.log_pos hYr))).mpr
  linarith only [hmass, hle]

#print axioms mem_primeBlock_iff
#print axioms eventually_primeBlock_card

end LiLiuRemoteSelberg

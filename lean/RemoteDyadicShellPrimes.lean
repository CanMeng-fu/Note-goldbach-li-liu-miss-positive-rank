import ThetaShortIntervals

noncomputable section
open Finset Filter

namespace LiLiuRemoteSelberg

def shellDyadicPrimes (X : ℕ) : Finset ℕ := (Ico X (2*X)).filter Nat.Prime

/-- Ordinary prime supply on each dyadic block of conductor intervals. -/
theorem eventually_dyadic_prime_supply :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)/2 ≤ (shellDyadicPrimes X).card*Real.log (2*X:ℕ) := by
  obtain ⟨X₀,hP⟩ := eventually_atTop.mp LiLiuThetaShortIntervals.central_short_theta_mass
  filter_upwards [eventually_ge_atTop (max X₀ 2)] with X hx
  have hn := (le_max_right ..).trans hx
  have hx₀ : X₀≤4*X := by have := (le_max_left ..).trans hx; omega
  let k := max 1 ⌊(Real.log (4*X:ℕ))^2⌋₊
  have hk : (1:ℝ)≤k := by exact_mod_cast (le_max_left 1 _)
  have hp := hP (4*X) hx₀ X (2*X:ℕ) (by push_cast; linarith) (by push_cast; linarith) (by
    change _/(200*(k:ℝ)) ≤ _
    apply (div_le_iff₀ (by positivity : 0<200*(k:ℝ))).mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) X)])
  let S := (Ioc X (2*X)).filter Nat.Prime
  have heq : Chebyshev.theta (2*X:ℕ)-Chebyshev.theta X = ∑ p∈S,Real.log p := by
    simp only [Chebyshev.theta,S,sum_filter,Nat.floor_natCast]
    have eq := sum_Ioc_consecutive (fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0) (Nat.zero_le X)
      (show X≤2*X by omega)
    linarith only [eq]
  have hnon : ¬(2*X).Prime := Nat.not_prime_mul (by decide) (by omega)
  have hs : S⊆shellDyadicPrimes X := by
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    have hh := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.1.le,lt_of_le_of_ne hh.2 (fun h => hnon (h ▸ hpr))⟩,hpr⟩
  rw [heq] at hp
  have hsum : (∑ p∈S,Real.log p) ≤ S.card*Real.log (2*X:ℕ) := by
    calc
      _ ≤ ∑ _p∈S,Real.log (2*X:ℕ) := sum_le_sum fun p hp => Real.log_le_log
        (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos) (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2)
      _ = _ := by simp
  have h := (hp.trans hsum).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
    (Real.log_natCast_nonneg (2*X)))
  push_cast at h ⊢
  linarith only [h]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_dyadic_prime_supply

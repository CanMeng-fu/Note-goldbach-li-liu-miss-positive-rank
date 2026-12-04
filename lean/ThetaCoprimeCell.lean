import Mathlib

namespace LiLiuThetaCells

open Finset

/-- Primes in the strict interval (N/3,N/2) are automatically reduced residues. -/
theorem coprime_of_central_prime {N p : ℕ} (hp : p.Prime)
    (lo : N < 3*p) (hi : 2*p < N) : p.Coprime N := by
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨j,rfl⟩
  have a : 2 < j := by
    by_contra! h
    have hj := Nat.mul_le_mul_left p h
    omega
  have b := Nat.mul_le_mul_left p a
  omega

/-- A first-moment lower bound for primes gives a coprime second-moment
lower bound on the half-open cell, with the extra logarithm kept. -/
theorem central_prime_squares {N : ℕ} (hN : 16 ≤ N) {u v : ℝ}
    (hu : 1/3 ≤ u) (huv : u ≤ v) (hv : v < 1/2) :
    (Real.log N / 2) * (Chebyshev.theta ((N:ℝ)*v) - Chebyshev.theta ((N:ℝ)*u)) ≤
      ∑ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ p.Coprime N ∧ (p:ℝ)/N ∈ Set.Ioc u v),
        Real.log (p : ℝ)^2 := by
  have npos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let a := (N:ℝ)*u
  let b := (N:ℝ)*v
  have ha : 0 ≤ a := mul_nonneg npos.le (by linarith)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left huv npos.le
  let S := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have sum_theta : Chebyshev.theta b - Chebyshev.theta a = ∑ p ∈ S, Real.log (p:ℝ) := by
    simp only [Chebyshev.theta, S, Finset.sum_filter]
    have eq := Finset.sum_Ioc_consecutive
      (fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0) (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hab)
    linarith only [eq]
  have loc {p : ℕ} (hp : p ∈ S) :
      p.Prime ∧ p.Coprime N ∧ (p:ℝ)/N ∈ Set.Ioc u v ∧ p < N ∧ Real.log N/2 ≤ Real.log p := by
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_Ioc.mp h
    have gt : a < p := Nat.lt_of_floor_lt h1
    have le : (p:ℝ) ≤ b := (Nat.le_floor_iff (ha.trans hab)).mp h2
    have lower : N/3 < (p:ℝ) := by
      dsimp only [a] at gt
      nlinarith only [gt, mul_nonneg npos.le (sub_nonneg.mpr hu)]
    have upper : (p:ℝ) < N/2 := by
      dsimp only [b] at le
      nlinarith only [le, mul_pos npos (sub_pos.mpr hv)]
    have cp := coprime_of_central_prime hp' (by exact_mod_cast (show (N:ℝ) < 3*p by linarith))
      (by exact_mod_cast (show (2:ℝ)*p < N by linarith))
    have h16 : 16 ≤ (N:ℝ) := by exact_mod_cast hN
    have sqrt_le : Real.sqrt N ≤ (p:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      nlinarith only [h16, lower, mul_nonneg (sub_nonneg.mpr lower.le)
        (show 0 ≤ (p:ℝ)+(N:ℝ)/3 by positivity), mul_nonneg npos.le (show 0 ≤ (N:ℝ)-9 by linarith)]
    have log_le := Real.log_le_log (Real.sqrt_pos.mpr npos) sqrt_le
    rw [Real.log_sqrt npos.le] at log_le
    refine ⟨hp', cp, ⟨(lt_div_iff₀ npos).mpr (by simpa only [a, mul_comm u] using gt),
      (div_le_iff₀ npos).mpr (by simpa only [b, mul_comm v] using le)⟩, ?_, by linarith⟩
    exact_mod_cast (show (p:ℝ) < N by linarith)
  change Real.log N / 2 * (Chebyshev.theta b - Chebyshev.theta a) ≤ _
  rw [sum_theta, Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ S, Real.log (p:ℝ)^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',_,_,_,hl⟩ := loc hp
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hl
        (Real.log_nonneg (by exact_mod_cast hp'.one_le))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp',cp,hw,hr,_⟩ := loc hp
        exact mem_filter.mpr ⟨mem_range.mpr hr,hp',cp,hw⟩
      · exact fun p _ _ => sq_nonneg _

end LiLiuThetaCells

#print axioms LiLiuThetaCells.central_prime_squares

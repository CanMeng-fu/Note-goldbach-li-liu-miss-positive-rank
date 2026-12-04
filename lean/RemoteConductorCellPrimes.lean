import RemoteShortShellSupply
import Conjectures.Goldbach.DyadicCellShortPrimeFloor

noncomputable section
open Filter Finset

namespace LiLiuRemoteSelberg

/-- A single conductor cell already has enough primes up to starting index
N^(1/3). This uses the frozen unconditional x^(3/4) short-interval theorem. -/
theorem eventually_single_cell_supply :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, 1≤j → j^3≤N →
      (N:ℝ)≤4*Real.log N*((shellIntervalPrimes N j 1).card:ℝ) := by
  obtain ⟨M,hwin⟩ := GoldbachOC103.uniform_nat_window_of_zero_weights GoldbachOC103.actual_zero_weight_bounds
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [eventually_ge_atTop (max 4 M),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (GoldbachPrimeBridge.primePowerCutoff C)] with N hn hcut
  intro j hj hjpow
  have hN : 4≤N := (le_max_left ..).trans hn
  have hNX : N≤j*N := by simpa only [one_mul] using Nat.mul_le_mul_right N hj
  have hNr : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hmax : 4*j*N≤N^2 := by
    rw [sq]
    apply Nat.mul_le_mul_right N
    by_cases hj' : j=1
    · simpa [hj'] using hN
    · have hb := Nat.pow_le_pow_left (by omega : 2≤j) 2
      exact (Nat.mul_le_mul_right j (show 4≤j^2 from hb)).trans ((by ring : j^2*j=j^3).le.trans hjpow)
  have hpow : (((j*N:ℕ):ℝ))^(3:ℕ)≤(N:ℝ)^4 := by
    rw [Nat.cast_mul,mul_pow,pow_succ (N:ℝ) 3,mul_comm ((N:ℝ)^3)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjpow) (by positivity)
  have hlen : ((j*N:ℕ):ℝ)^(3/4:ℝ)≤N := by
    have hh := Real.rpow_le_rpow (by positivity : 0≤((j*N:ℕ):ℝ)^3) hpow (by norm_num : (0:ℝ)≤1/4)
    rw [←Real.rpow_natCast_mul (by positivity : 0≤((j*N:ℕ):ℝ)),
      ←Real.rpow_natCast_mul hNr.le] at hh
    norm_num [Nat.cast_ofNat] at hh ⊢
    exact hh
  have h := hwin (j*N) N (((le_max_right ..).trans hn).trans hNX) hlen hNX
  rw [GoldbachR11WindowBridge.norm_actual_principal_window_eq_abs_psi] at h
  have ht := GoldbachPrimeBridge.theta_floor_of_psi_error C (j*N:ℕ) N hC
    (hcut.trans (Nat.cast_le.mpr hNX)) hlen (Nat.cast_le.mpr hNX) h
  have hθ : ((1*N:ℕ):ℝ)/2 ≤ Chebyshev.theta ((j+1)*N:ℕ)-Chebyshev.theta (j*N:ℕ) := by
    simpa only [one_mul,Nat.add_one_mul,Nat.cast_add] using ht
  simpa only [one_mul] using shell_interval_card_of_theta (by omega : 2≤N) (by decide : 0<1) hj hmax hθ

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_single_cell_supply

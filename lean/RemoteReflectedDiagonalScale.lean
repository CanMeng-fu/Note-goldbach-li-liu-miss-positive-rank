import RemoteReflectedDiagonalMass

noncomputable section
open Finset Filter
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

def reflectionWidth (N : ℕ) (ρ : ℝ) : ℕ := ⌈(N:ℝ)*(Real.log N)^ρ⌉₊

/-- Summing the short-interval reflected-prime sieve over every multiple of N
gives o(log² N) absolute scalar mass for a diagonal band of width N(log N)^ρ. -/
theorem eventually_reflected_diagonal_mass {D ρ a : ℝ} (hD : 1≤D) (hρ : 0<ρ) (hρ' : ρ<1) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ w : ℕ → ℕ → ℝ,
      (∀ p q, w p q≠0 → reflectedNear N (reflectionWidth N ρ) p q) →
      windowPairMass N D w ≤ a*(Real.log N)^2 := by
  let ε := (1-ρ)/2
  have hε : 0<ε := by dsimp only [ε]; linarith
  let C := 16456*5*(D+1)^ε*D^2*(D+2)
  have hC : 0<C := by dsimp only [C]; positivity [zero_lt_one.trans_le hD]
  obtain ⟨H₀,hbound⟩ := reflected_diagonal_mass_bound
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_singular_le_log_rpow ε hε)
  filter_upwards [eventually_ge_atTop (max (max K H₀) 2),hl.eventually_ge_atTop 1,
    eventually_product_power_budget hε hρ (show ε+ε+ρ=1 by dsimp only [ε]; ring)
      (show 0<C/2 by positivity) ha] with N hn hL1 hbudget
  intro he w hw
  let L := Real.log N
  let H := reflectionWidth N ρ
  let Y := 2*H+1
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  change 1≤L at hL1
  have hn' : 2≤N := (le_max_right ..).trans hn
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hR : 1≤L^ρ := Real.one_le_rpow hL1 hρ.le
  have hNR : (N:ℝ)≤(N:ℝ)*L^ρ := le_mul_of_one_le_right hN.le hR
  have hNH : N≤H := by exact_mod_cast hNR.trans (Nat.le_ceil _)
  have hNM : N≤M := Nat.le_floor ((Real.exp_log hN).symm.le.trans
    (Real.exp_le_exp.mpr (le_mul_of_one_le_left hL.le hD)))
  have hM : 0<M := (show 0<N by omega).trans_le hNM
  have hlogM := (Real.log_le_log (Nat.cast_pos.mpr hM) (Nat.floor_le (Real.exp_pos (D*L)).le)).trans_eq
    (Real.log_exp _)
  have hlogJ : Real.log (2*M:ℕ) ≤ (D+1)*L := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hM.ne')]
    linarith only [hlogM,hL1,Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hlogY : L≤Real.log Y := Real.log_le_log hN (Nat.cast_le.mpr (by dsimp only [Y]; omega))
  have hg (j : ℕ) (hj : j∈Icc 1 (2*M)) : CentralSelberg.singular (j*N)≤(D+1)^ε*L^ε := by
    have hbase := hK (2*M) (le_trans ((le_max_left K H₀).trans ((le_max_left ..).trans hn)) (by omega)) (j*N)
      (Nat.mul_pos (mem_Icc.mp hj).1 (by omega))
      (by rw [sq]; exact Nat.mul_le_mul (mem_Icc.mp hj).2 (by omega))
    exact hbase.trans ((Real.rpow_le_rpow (Real.log_natCast_nonneg _) hlogJ hε.le).trans_eq
      (Real.mul_rpow (by linarith : 0≤D+1) hL.le))
  have hb := hbound (N:=N) (D:=D) (H:=H)
    (show H₀≤Y by have := (le_max_right K H₀).trans ((le_max_left ..).trans hn); dsimp only [Y]; omega)
    (show 0<H by omega) (show 0<N by omega) he (zero_lt_one.trans_le hD).le
    (show 0≤(D+1)^ε*L^ε by positivity [show 0<D+1 by linarith])
    (hlogM.trans (mul_le_mul_of_nonneg_left hlogY (zero_lt_one.trans_le hD).le)) hg w hw
  have hY : (Y:ℝ)/N ≤ 5*L^ρ := by
    apply (div_le_iff₀ hN).mpr
    have hc := Nat.ceil_lt_add_one (mul_nonneg hN.le (zero_le_one.trans hR))
    change (H:ℝ)<(N:ℝ)*L^ρ+1 at hc
    change ((2*H+1:ℕ):ℝ) ≤ _
    push_cast
    linarith only [hc,hNR,show (2:ℝ)≤N by exact_mod_cast hn']
  apply hb.trans
  change 16456*((Y:ℝ)/N)*((D+1)^ε*L^ε)*D^2*(1+Real.log (2*M:ℕ)) ≤ _
  calc
    _ ≤ 16456*(5*L^ρ)*((D+1)^ε*L^ε)*D^2*((D+2)*L) := by
      gcongr
      linarith only [hlogJ,hL1]
    _ = 2*(C/2)*L*L^ε*L^ρ := by dsimp only [C]; ring
    _ ≤ _ := hbudget

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_reflected_diagonal_mass

import RemoteDyadicPairedPrimes

noncomputable section
open Finset Filter

namespace LiLiuRemoteSelberg

def shellDyadicSingles (N J : ℕ) : Finset ℕ :=
  shellDyadicPrimes (J*N) \ shellDyadicPaired N J

/-- In every dyadic interval of complete conductor cells up to N²/4,
an asymptotically full fraction of its primes have composite reflections.
The assertion is uniform in the starting cell J. -/
theorem eventually_dyadic_paired_fraction :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ J : ℕ, 0<J → 4*J*N≤N^2 →
      ((shellDyadicPaired N J).card:ℝ)*Real.sqrt (Real.log N) ≤
        16456*((shellDyadicPrimes (J*N)).card:ℝ) ∧
      ((J*N:ℕ):ℝ) ≤ 4*Real.log N*((shellDyadicPrimes (J*N)).card:ℝ) := by
  obtain ⟨X₀,hprime⟩ := eventually_atTop.mp eventually_dyadic_prime_supply
  filter_upwards [eventually_ge_atTop (max 2 X₀),eventually_dyadic_paired_bound] with N hn hb
  intro he J hJ hmax
  let X := J*N
  let L := Real.log N
  have hN : 1<N := (le_max_left ..).trans hn
  have hL : 0<L := Real.log_pos (by exact_mod_cast hN)
  have hNX : N≤X := by simpa only [one_mul] using Nat.mul_le_mul_right N (show 1≤J from hJ)
  have hX : 0<X := (Nat.zero_lt_of_lt hN).trans_le hNX
  have ht := hprime X (((le_max_right ..).trans hn).trans hNX)
  have hd : 2*X≤N^2 := (show 2*X≤4*J*N by dsimp only [X]; nlinarith only [Nat.zero_le (J*N)]).trans hmax
  have hlog : Real.log (2*X:ℕ)≤2*L := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0<2) hX)) (Nat.cast_le.mpr hd : ((2*X:ℕ):ℝ)≤_)
    simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using hh
  have hp := ht.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
  have hmain : (X:ℝ)≤4*L*((shellDyadicPrimes X).card:ℝ) := by linarith only [hp]
  refine ⟨?_,hmain⟩
  have hsmall := hb he J hJ hmax
  calc
    _ ≤ (4114*(X:ℝ)*Real.sqrt L/L^2)*Real.sqrt L := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg L)
    _ = 4114*(X:ℝ)/L := by field_simp; nlinarith only [Real.sq_sqrt hL.le]
    _ ≤ 16456*((shellDyadicPrimes X).card:ℝ) := (div_le_iff₀ hL).mpr (by linarith only [hmain])

/-- The positive reciprocal-prime diagonal surviving within individual long
cells is at least a fixed multiple of log N on every dyadic scale. -/
theorem eventually_dyadic_single_energy :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ J : ℕ, 0<J → 4*J*N≤N^2 →
      Real.log N/16 ≤ ∑ p∈shellDyadicSingles N J,(Real.log p)^2/(p:ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_dyadic_paired_fraction,hl.eventually_ge_atTop ((32912:ℝ)^2),eventually_ge_atTop (2:ℕ)] with N hfrac hb hn
  intro he J hJ hmax
  let X := J*N
  let L := Real.log N
  let P := shellDyadicPrimes X
  let B := shellDyadicPaired N J
  let U := shellDyadicSingles N J
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn : (1:ℝ)<N)
  have hNX : N≤X := by simpa only [one_mul] using Nat.mul_le_mul_right N (show 1≤J from hJ)
  have hX : 0<(X:ℝ) := Nat.cast_pos.mpr ((Nat.zero_lt_of_lt hn).trans_le hNX)
  have hroot : 32912≤Real.sqrt L := (Real.le_sqrt (by norm_num) hL.le).mpr hb
  obtain ⟨hbnd,hsup⟩ := hfrac he J hJ hmax
  have hcard : U.card+B.card=P.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have hc : (U.card:ℝ)+(B.card:ℝ)=(P.card:ℝ) := by exact_mod_cast hcard
  have hsmall : (P.card:ℝ)≤2*(U.card:ℝ) := by
    have h := (mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg (α:=ℝ) B.card)).trans hbnd
    linarith only [h,hc]
  have hsum : (U.card:ℝ)*(L^2/(2*(X:ℝ))) ≤ ∑ p∈U,(Real.log p)^2/(p:ℝ) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum fun p hp => ?_
    have hmem := mem_filter.mp (mem_sdiff.mp hp).1
    have hr := mem_Ico.mp hmem.1
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<N)) (Nat.cast_le.mpr (hNX.trans hr.1))
    apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hL.le hlog 2) (Nat.cast_pos.mpr hmem.2.pos)
    exact_mod_cast hr.2.le
  apply le_trans _ hsum
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0<2*(X:ℝ))).mpr
  change (X:ℝ)≤4*L*(P.card:ℝ) at hsup
  have hh := hsup.trans (mul_le_mul_of_nonneg_left hsmall (by positivity : 0≤4*L))
  nlinarith only [mul_le_mul_of_nonneg_left hh hL.le]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_dyadic_paired_fraction
#print axioms LiLiuRemoteSelberg.eventually_dyadic_single_energy

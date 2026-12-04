import RemoteDyadicShellPrimes
import SignedShiftSieve
import RemoteLowSieveFactor

noncomputable section
open Finset Filter
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

def shellMate (N p : ℕ) : ℕ := (2*(p/N)+1)*N-p

def shellDyadicPaired (N J : ℕ) : Finset ℕ :=
  (shellDyadicPrimes (J*N)).filter (fun p => (shellMate N p).Prime)

def shellIntervalPrimes (N J m : ℕ) : Finset ℕ := (Ico (J*N) ((J+m)*N)).filter Nat.Prime

def shellIntervalPaired (N J m : ℕ) : Finset ℕ :=
  (shellIntervalPrimes N J m).filter (fun p => (shellMate N p).Prime)

/-- The proportion of paired integers is uniformly small on any consecutive
set of full conductor intervals. Both ends of a reflected pair are counted. -/
theorem eventually_shell_interval_paired_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ J m : ℕ, m≤J → 4*J*N≤N^2 →
      ((shellIntervalPaired N J m).card:ℝ) ≤ 4114*((m*N:ℕ):ℝ)*Real.sqrt (Real.log N)/(Real.log N)^2 := by
  obtain ⟨N₀,hpair⟩ := LiLiuSignedShiftSieve.signed_prime_pairs
  filter_upwards [eventually_ge_atTop (max 2 N₀), eventually_singular_le_log_rpow (1/2:ℝ) (by norm_num)] with N hn hs
  intro he J m hm hmax
  have hN : 0<N := by have := (le_max_left ..).trans hn; omega
  let I := Ico J (J+m)
  let cell (j : ℕ) := (Ico (j*N) (j*N+N)).filter (fun p : ℕ => p.Prime ∧ ((2*j+1)*N-p).Prime)
  have hc (j : ℕ) (hj : j∈I) : ((cell j).card:ℝ) ≤ 4114*(N:ℝ)*Real.sqrt (Real.log N)/(Real.log N)^2 := by
    let d := (2*j+1)*N
    have hd : 0<d := Nat.mul_pos (by omega) hN
    have hd' : d≤N^2 := (Nat.mul_le_mul_right N (show 2*j+1≤4*J by have := (mem_Ico.mp hj).2; omega)).trans hmax
    have hsing : CentralSelberg.singular d≤Real.sqrt (Real.log N) := by
      simpa only [Real.sqrt_eq_rpow] using hs d hd hd'
    apply (hpair N ((le_max_right ..).trans hn) d (j*N) hd (dvd_mul_of_dvd_right he.two_dvd _)).2.trans
    gcongr
  have hsub : shellIntervalPaired N J m⊆I.biUnion cell := by
    intro p hp
    obtain ⟨hp,hmate⟩ := mem_filter.mp hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hp
    have hj : p/N∈I := mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hN).mpr hlo,
      (Nat.div_lt_iff_lt_mul hN).mpr hhi⟩
    have hhi' := Nat.lt_mul_div_succ p hN
    rw [Nat.mul_add_one,Nat.mul_comm N (p/N)] at hhi'
    exact mem_biUnion.mpr ⟨p/N,hj,mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.div_mul_le_self ..,hhi'⟩,hpr,hmate⟩⟩
  have hh : ((shellIntervalPaired N J m).card:ℝ) ≤ ∑ j∈I,((cell j).card:ℝ) := by
    exact_mod_cast ((card_le_card hsub).trans (card_biUnion_le))
  apply hh.trans ((sum_le_sum hc).trans_eq ?_)
  simp only [sum_const,nsmul_eq_mul,I,Nat.card_Ico]
  rw [Nat.add_sub_cancel_left,Nat.cast_mul]
  ring

theorem eventually_dyadic_paired_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ J : ℕ, 0<J → 4*J*N≤N^2 →
      ((shellDyadicPaired N J).card:ℝ) ≤ 4114*((J*N:ℕ):ℝ)*Real.sqrt (Real.log N)/(Real.log N)^2 := by
  filter_upwards [eventually_shell_interval_paired_bound] with N hb
  intro he J _ hmax
  simpa only [shellDyadicPaired,shellDyadicPrimes,shellIntervalPaired,shellIntervalPrimes,
    ←two_mul,Nat.mul_assoc] using hb he J J le_rfl hmax

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_dyadic_paired_bound
#print axioms LiLiuRemoteSelberg.eventually_shell_interval_paired_bound

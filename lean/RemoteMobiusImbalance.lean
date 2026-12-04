import RemoteDivisorImbalance
import RemotePrimeIndicatorVariation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

def truncatedMobius (R n : ℕ) : ℝ :=
  ∑ d∈Icc 1 R,(moebius d:ℝ)*divisorFlag d n

def factorResidual (R n : ℕ) : ℝ := truncatedMobius R n-primeFlag n

/-- Summing the exact single-divisor discrepancy costs at most the divisor
cutoff on every row, even when the shift length greatly exceeds that cutoff. -/
theorem truncated_mobius_prefix {N p : ℕ} (hp : p.Coprime N) (hs : p<N) (R J : ℕ) :
    |∑ j∈Icc 1 J,(truncatedMobius R (j*N+p)-truncatedMobius R (j*N-p))|≤(R:ℝ) := by
  simp only [truncatedMobius,←sum_sub_distrib,←mul_sub]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d∈Icc 1 R,(1:ℝ) := by
      apply sum_le_sum fun d hd => ?_
      rw [←mul_sum,abs_mul]
      have hd' : |(moebius d:ℝ)|≤1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
      exact (mul_le_mul hd' (reflected_divisor_prefix (mem_Icc.mp hd).1 hp hs J) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

private theorem truncated_mobius_small_cofactor {q b R : ℕ} (hq : q.Prime) (hr : R<q) (hb : 0<b) (hbr : b≤R) :
    factorResidual R (q*b)=0 := by
  have equiv (d : ℕ) (hd : d∈Icc 1 R) : d∣q*b ↔ d∣b := by
    have hdp := (mem_Icc.mp hd).1
    have hc : q.Coprime d := hq.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr ((mem_Icc.mp hd).2.trans_lt hr)) (Nat.le_of_dvd hdp h))
    exact ⟨hc.symm.dvd_of_dvd_mul_left,fun h => h.mul_left _⟩
  have hsum : truncatedMobius R (q*b)=(∑ d∈b.divisors,(moebius d:ℝ)) := by
    have hset : (Icc 1 R).filter (fun d => d∣b)=b.divisors := by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hb.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hb,(Nat.le_of_dvd hb h.1).trans hbr⟩,h.1⟩⟩
    rw [←hset,sum_filter]
    apply sum_congr rfl fun d hd => ?_
    by_cases h : d∣b <;> simp [divisorFlag,equiv d hd,h]
  have hmo : (∑ d∈b.divisors,(moebius d:ℝ))=(if b=1 then 1 else 0 : ℝ) := by
    have h : (∑ d∈b.divisors,moebius d)=(if b=1 then 1 else 0 : ℤ) := by
      rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
    by_cases he : b=1 <;> simp only [he,ite_true,ite_false] at h ⊢ <;> exact_mod_cast h
  unfold factorResidual
  rw [hsum,hmo]
  simp [primeFlag,Nat.prime_mul_iff,hq,hq.ne_one]

/-- Beyond R³, every nonzero residual admits a factorization with *both*
factors larger than R. This is pointwise, before any averaging in N. -/
theorem factor_residual_support {n R : ℕ} (hR : 1≤R) (hn : R^3<n) (hw : factorResidual R n≠0) :
    ∃ a b : ℕ, R<a ∧ R<b ∧ n=a*b := by
  classical
  let S := (Icc 1 (R^2)).filter fun d => d∣n
  have hr2 : 1≤R^2 := one_le_pow₀ hR
  have hne : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hr2⟩,one_dvd _⟩⟩
  let m := S.max' hne
  have hm : m∈S := S.max'_mem hne
  obtain ⟨hmI,hmd⟩ := mem_filter.mp hm
  obtain ⟨hm1,hm2⟩ := mem_Icc.mp hmI
  obtain ⟨k,hk⟩ := hmd
  have hkr : R<k := by
    by_contra! h
    have hh := Nat.mul_le_mul hm2 h
    rw [←hk,←pow_succ] at hh
    exact (not_le_of_gt hn) hh
  by_cases hmr : R < m
  · exact ⟨m,k,hmr,hkr,hk⟩
  obtain ⟨q,hq,b,hb⟩ := Nat.exists_prime_and_dvd (show k≠1 by omega)
  have hqr : R<q := by
    by_contra! hh
    have hx : m*q≤R^2 := by simpa [sq] using Nat.mul_le_mul (le_of_not_gt hmr) hh
    have hx₁ : 0 < m*q := Nat.mul_pos hm1 hq.pos
    have hx₂ : m*q∣n := ⟨b,by rw [hk,hb]; ring⟩
    have hx₃ : m*q∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hx₁,hx⟩,hx₂⟩
    have hle : m*q ≤ m := S.le_max' _ hx₃
    have hlt := Nat.mul_lt_mul_of_pos_left hq.one_lt hm1
    exact (not_le_of_gt (by simpa using hlt)) hle
  have he : n=q*(m*b) := by rw [hk,hb]; ring
  have hmpos : 0 < m*b := by
    by_contra! h
    have hz : m*b=0 := by omega
    rw [he,hz,mul_zero] at hn
    omega
  by_cases hbig : R < m*b
  · exact ⟨q,m*b,hqr,hbig,he⟩
  · exact False.elim (hw (he ▸ truncated_mobius_small_cofactor hq hqr hmpos (le_of_not_gt hbig)))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.truncated_mobius_prefix
#print axioms LiLiuRemoteSelberg.factor_residual_support

import RemoteVaughanFactors

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

private theorem cut_left_apply (R n : ℕ) (hn : n≠0) (f g : ArithmeticFunction ℝ) :
    (cutArithmetic R f*g) n = ∑ d∈Icc 1 R,if d∣n then f d*g (n/d) else 0 := by
  classical
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (f:=fun d b => cutArithmetic R f d*g b)]
  have hset : n.divisors.filter (fun d => d≤R)=(Icc 1 R).filter (fun d => d∣n) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (Nat.pos_of_ne_zero hn),h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,hn⟩,h.1.2⟩⟩
  rw [←sum_filter,hset.symm,sum_filter]
  apply sum_congr rfl fun d _ => ?_
  change (if d≤R then f d else 0)*g (n/d)=_
  split_ifs <;> simp

def logDivisorRow (d n : ℕ) := divisorFlag d n / Real.log n

def lowDivisorModel (R n : ℕ) : ℝ :=
  truncatedMobius R n -
    ∑ d∈Icc 1 R,(moebius d:ℝ)*Real.log d*logDivisorRow d n -
    ∑ d∈Icc 1 R,∑ e∈Icc 1 R,(moebius d:ℝ)*vonMangoldt e*logDivisorRow (d*e) n

/-- All terms other than the separated two-factor convolution and the prime
power correction are explicit normalized single-divisor tests. -/
theorem low_vaughan_normalized (R n : ℕ) (hn : 1<n) :
    lowVaughan R n/Real.log n=lowDivisorModel R n := by
  classical
  have hn0 : n≠0 := by omega
  have hlog : Real.log n≠0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  let a := cutArithmetic R (moebius : ArithmeticFunction ℝ)
  let b := cutArithmetic R vonMangoldt
  have hfirst : (a*ArithmeticFunction.log) n/Real.log n=truncatedMobius R n-
      ∑ d∈Icc 1 R,(moebius d:ℝ)*Real.log d*logDivisorRow d n := by
    rw [cut_left_apply R n hn0,Finset.sum_div,truncatedMobius,←sum_sub_distrib]
    apply sum_congr rfl fun d hd => ?_
    by_cases h : d∣n
    · have hd0 : d≠0 := by have := (mem_Icc.mp hd).1; omega
      have he : Real.log (n/d:ℕ)=Real.log n-Real.log d := by
        rw [Nat.cast_div h (by exact_mod_cast hd0),Real.log_div (by exact_mod_cast hn0) (by exact_mod_cast hd0)]
      simp only [h,ite_true,ArithmeticFunction.log_apply,ArithmeticFunction.intCoe_apply,he,logDivisorRow,divisorFlag,mul_one]
      field_simp
    · simp [h,logDivisorRow,divisorFlag]
  have hsecond : ((a*b)*(zeta : ArithmeticFunction ℝ)) n/Real.log n=
      ∑ d∈Icc 1 R,∑ e∈Icc 1 R,(moebius d:ℝ)*vonMangoldt e*logDivisorRow (d*e) n := by
    rw [mul_assoc,cut_left_apply R n hn0,Finset.sum_div]
    apply sum_congr rfl fun d hd => ?_
    by_cases h : d∣n
    · have hq : n/d≠0 := fun hq => hn0 (by rw [←Nat.div_mul_cancel h,hq,zero_mul])
      rw [ite_eq_left h,cut_left_apply R (n/d) hq,Finset.mul_sum,Finset.sum_div]
      apply sum_congr rfl fun e he => ?_
      have equiv : e∣n/d ↔ d*e∣n := by
        simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd (a:=e) h)
      by_cases hv : e∣n/d
      · have hz : (n/d)/e≠0 := fun hz => hq (by rw [←Nat.div_mul_cancel hv,hz,zero_mul])
        simp [hv,equiv.mp hv,logDivisorRow,divisorFlag,ArithmeticFunction.zeta_apply,hz]; ring
      · simp [hv,mt equiv.mpr hv,logDivisorRow,divisorFlag]
    · rw [ite_eq_right h,zero_div]
      symm
      apply sum_eq_zero fun e _ => ?_
      have hno : ¬d*e∣n := fun hv => h ((dvd_mul_right ..).trans hv)
      simp [hno,logDivisorRow,divisorFlag]
  change ((a*ArithmeticFunction.log) n-((a*b)*(zeta : ArithmeticFunction ℝ)) n)/Real.log n=_
  rw [sub_div,hfirst,hsecond]; rfl

def properPowerCorrection (n : ℕ) : ℝ := vonMangoldt n/Real.log n-primeFlag n

theorem proper_power_correction_support {n : ℕ} (hn : 1<n) (hw : properPowerCorrection n≠0) :
    ∃ p e : ℕ, p.Prime ∧ 2≤e ∧ n=p^e ∧ properPowerCorrection n=1/(e:ℝ) := by
  have hlog : Real.log n≠0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hc : ¬n.Prime := fun hp => hw (by simp [properPowerCorrection,primeFlag,hp,vonMangoldt_apply_prime hp,hlog])
  have hpow : IsPrimePow n := by
    by_contra h
    exact hw (by simp [properPowerCorrection,primeFlag,hc,vonMangoldt_eq_zero_iff.mpr h])
  obtain ⟨p,e,hp,he,heq⟩ := (isPrimePow_nat_iff n).mp hpow
  have he2 : 2≤e := by
    by_contra! h
    have : e=1 := by omega
    have hpn : p=n := by simpa [this] using heq
    exact hc (hpn ▸ hp)
  refine ⟨p,e,hp,he2,heq.symm,?_⟩
  unfold properPowerCorrection; rw [show primeFlag n=0 by simp [primeFlag,hc],sub_zero,←heq,
    vonMangoldt_apply_pow he.ne',vonMangoldt_apply_prime hp,Nat.cast_pow,Real.log_pow]
  have hpl := (Real.log_pos (by exact_mod_cast hp.one_lt) : 0<Real.log p).ne'
  have he' : (e:ℝ)≠0 := by exact_mod_cast he.ne'
  field_simp

theorem ordinary_vaughan_split {n R : ℕ} (hn : 1<n) (hr : R<n) :
    primeFlag n+(highVaughan R n/Real.log n+properPowerCorrection n)=lowDivisorModel R n := by
  have hid := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan_cut_identity R)
  change vonMangoldt n=(if n≤R then vonMangoldt n else 0)+lowVaughan R n-highVaughan R n at hid
  rw [ite_eq_right (not_le.mpr hr),zero_add] at hid
  rw [←low_vaughan_normalized R n hn,properPowerCorrection,hid,sub_div]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_vaughan_normalized
#print axioms LiLiuRemoteSelberg.ordinary_vaughan_split
#print axioms LiLiuRemoteSelberg.proper_power_correction_support

import RemoteMobiusImbalance
import RemoteSiftedImbalance

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

def screenedMobius (R : ℕ) (E : Finset ℕ) (n : ℕ) := siftFlag E n*truncatedMobius R n

def screenedResidual (R : ℕ) (E : Finset ℕ) (n : ℕ) := siftFlag E n*factorResidual R n

theorem screened_prime_split {n : ℕ} (R : ℕ) (E : Finset ℕ) (hE : ∀ d∈E,1<d ∧ d<n) :
    primeFlag n+screenedResidual R E n=screenedMobius R E n := by
  have hp : siftFlag E n*primeFlag n=primeFlag n := by
    by_cases hn : n.Prime
    · have ht := sifted_split E hE
      simp only [siftedComposite,primeFlag,hn,ite_true,sub_zero] at ht
      simp [primeFlag,hn,←ht]
    · simp [primeFlag,hn]
  unfold screenedResidual screenedMobius factorResidual
  rw [mul_sub,hp]; ring

theorem screened_mobius_prefix {N p : ℕ} (hp : p.Coprime N) (hs : p<N) (R J : ℕ)
    (E : Finset ℕ) (hE : ∀ d∈E,0<d) :
    |∑ j∈Icc 1 J,(screenedMobius R E (j*N+p)-screenedMobius R E (j*N-p))|≤(R:ℝ)*2^E.card := by
  have hterm (n : ℕ) : screenedMobius R E n=∑ d∈Icc 1 R,(moebius d:ℝ)*(divisorFlag d n*siftFlag E n) := by
    simp only [screenedMobius,truncatedMobius,mul_sum]
    exact sum_congr rfl fun d _ => by ring
  simp only [hterm,←sum_sub_distrib,←mul_sub]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d∈Icc 1 R,(2:ℝ)^E.card := by
      apply sum_le_sum fun d hd => ?_
      rw [←mul_sum,abs_mul]
      have hd' : |(moebius d:ℝ)|≤1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
      exact (mul_le_mul hd' (sifted_divisor_prefix hp hs J E hE d (mem_Icc.mp hd).1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

theorem screened_residual_support {R n : ℕ} {E : Finset ℕ} (hr : 1≤R) (hn : R^3<n)
    (hw : screenedResidual R E n≠0) :
    (∀ d∈E,¬d∣n) ∧ ∃ a b : ℕ, R<a ∧ R<b ∧ n=a*b := by
  have hs : ∀ d∈E,¬d∣n := by
    by_contra h
    exact hw (by simp [screenedResidual,siftFlag,h])
  exact ⟨hs,factor_residual_support hr hn (fun hf => hw (by simp [screenedResidual,hf]))⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.screened_prime_split
#print axioms LiLiuRemoteSelberg.screened_mobius_prefix
#print axioms LiLiuRemoteSelberg.screened_residual_support

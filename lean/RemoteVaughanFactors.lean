import RemoteMobiusImbalance
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

def cutArithmetic (R : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤R then f n else 0,by simp⟩

def lowVaughan (R : ℕ) : ArithmeticFunction ℝ :=
  let a := cutArithmetic R (moebius : ArithmeticFunction ℝ)
  let b := cutArithmetic R vonMangoldt
  a*ArithmeticFunction.log-(a*b)*(zeta : ArithmeticFunction ℝ)

def highVaughan (R : ℕ) : ArithmeticFunction ℝ :=
  (cutArithmetic R (moebius : ArithmeticFunction ℝ)*(zeta : ArithmeticFunction ℝ)-1)*
    (vonMangoldt-cutArithmetic R vonMangoldt)

theorem vaughan_cut_identity (R : ℕ) :
    vonMangoldt=cutArithmetic R vonMangoldt + lowVaughan R-highVaughan R := by
  have hlog := vonMangoldt_mul_zeta
  unfold lowVaughan highVaughan
  rw [←hlog]
  ring

private theorem cut_mobius_zeta_apply (R n : ℕ) (hn : n≠0) :
    (cutArithmetic R (moebius : ArithmeticFunction ℝ)*(zeta : ArithmeticFunction ℝ)) n=truncatedMobius R n := by
  classical
  rw [coe_mul_zeta_apply]
  have hset : n.divisors.filter (fun d => d≤R) = (Icc 1 R).filter (fun d => d∣n) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (Nat.pos_of_ne_zero hn),h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,hn⟩,h.1.2⟩⟩
  calc
    _ = ∑ d∈n.divisors.filter (fun d => d≤R),(moebius d:ℝ) := by rw [sum_filter]; rfl
    _ = _ := by
      rw [hset,sum_filter]; unfold truncatedMobius
      exact sum_congr rfl (fun d _ => by by_cases hd : d∣n <;> simp [divisorFlag,hd])

/-- The Type II coefficient is separable in the two factors; the small-factor
identity 1=μ*ζ removes its entire range of short first factors. -/
theorem high_vaughan_factorization {R : ℕ} (hr : 1≤R) (n : ℕ) :
    highVaughan R n=∑ t∈n.divisorsAntidiagonal,
      if R<t.1 ∧ R<t.2 then truncatedMobius R t.1*vonMangoldt t.2 else 0 := by
  classical
  rw [highVaughan,ArithmeticFunction.mul_apply]
  apply sum_congr rfl fun t ht => ?_
  obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp ht
  have hx : t.1≠0 := fun hx => hn (by rw [←hprod,hx,zero_mul])
  change ((cutArithmetic R (moebius : ArithmeticFunction ℝ)*(zeta : ArithmeticFunction ℝ)) t.1-
      (1 : ArithmeticFunction ℝ) t.1)*(vonMangoldt t.2-(if t.2≤R then vonMangoldt t.2 else 0))=_
  by_cases h₁ : t.1≤R
  · have he : (cutArithmetic R (moebius : ArithmeticFunction ℝ)*(zeta : ArithmeticFunction ℝ)) t.1 =
        (1 : ArithmeticFunction ℝ) t.1 := by
      rw [←coe_moebius_mul_coe_zeta (R:=ℝ),coe_mul_zeta_apply,coe_mul_zeta_apply]
      exact sum_congr rfl (fun d hd => by
        have h := (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.mem_divisors.mp hd).1).trans h₁
        simp [cutArithmetic,h])
    simp [he,not_lt.mpr h₁]
  · by_cases h₂ : t.2≤R
    · simp [h₂,not_lt.mpr h₂]
    · have ht1 : t.1≠1 := by omega
      rw [cut_mobius_zeta_apply R t.1 hx]
      simp [ArithmeticFunction.one_apply,ht1,h₂,lt_of_not_ge h₁,lt_of_not_ge h₂]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.vaughan_cut_identity
#print axioms LiLiuRemoteSelberg.high_vaughan_factorization

import RemoteGrhSignedPrimePrefix
import RemoteMidpointPowerCorrection

noncomputable section
open Finset ConditionalGoldbach Complex ArithmeticFunction
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
namespace LiLiuRemoteSelberg

def rowCoefficientNorm (S : Finset ℕ) (a : ℕ→ℂ) := Real.sqrt (∑ p∈S,‖a p‖^2)

def criticalRowAmplitude (N M p : ℕ) (w : ℕ→ℂ) (t : ℝ) (n : ℕ) :=
  factorRowAmplitude N M p w n*(n:ℂ)^criticalFactorPoint t

theorem reflected_mangoldt_row {N M p : ℕ} (hn : 4≤N) (hp : 0<p) (hs : 2*p<N) (hcop : p.Coprime N)
    (w : ℕ→ℂ) (hcut : ∀ j∈Icc 1 (M+1),M<j*N+p → w j=0) (t : ℝ) :
    (∑ j∈Icc 1 (M+1),w j*((vonMangoldt (j*N+p)/Real.log (j*N+p:ℕ)-vonMangoldt (j*N-p)/Real.log (j*N-p:ℕ):ℝ):ℂ))=
      ∑ n∈Icc 1 M,criticalRowAmplitude N M p w t n*(residueSign N p n*criticalPrimeAtom n t) := by
  let A := factorRowAmplitude N M p w
  let g (n : ℕ) := A n*(vonMangoldt n:ℂ)
  have hr := short_shift_reindex (M:=M) hn hp hs hcop g (fun n hi => by
    have hh : ¬(n∈Icc 1 M ∧ n≠p) := fun h => hi h.1
    simp only [g,A,factorRowAmplitude,ite_eq_right hh,zero_mul])
  have hend (j : ℕ) (hj : j∈Icc 1 (M+1)) (q : ℕ) (hq : q=j*N+p ∨ q=j*N-p) :
      g q=w j*((vonMangoldt q/Real.log q:ℝ):ℂ) := by
    have hbase := le_mul_of_one_le_left (Nat.zero_le N) (mem_Icc.mp hj).1
    have hqp : q≠p := by rcases hq with h|h <;> omega
    have hpos : 0<q := by rcases hq with h|h <;> omega
    have hl : nearestShift N q=j := by rcases hq with rfl|rfl <;> first | exact (nearest_shift_endpoints hs (mem_Icc.mp hj).1).1 | exact (nearest_shift_endpoints hs (mem_Icc.mp hj).1).2
    by_cases hi : q∈Icc 1 M
    · simp only [g,A,factorRowAmplitude,ite_eq_left (And.intro hi hqp),hl,Complex.ofReal_div]; ring
    · have hhigh : M<q := by simp [mem_Icc] at hi; omega
      have hw := hcut j hj (by rcases hq with h|h <;> omega)
      have hh : ¬(q∈Icc 1 M ∧ q≠p) := fun h => hi h.1
      simp only [g,A,factorRowAmplitude,ite_eq_right hh,hw,zero_mul]
  calc
    _ = ∑ j∈Icc 1 (M+1),(g (j*N+p)-g (j*N-p)) := by
      apply sum_congr rfl fun j hj => ?_; rw [hend j hj _ (Or.inl rfl),hend j hj _ (Or.inr rfl),Complex.ofReal_sub]; ring
    _ = _ := by
      rw [←hr]; apply sum_congr rfl fun n hn' => ?_
      by_cases he : n=p
      · simp [he,criticalRowAmplitude,factorRowAmplitude]
      · have hnc : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (show 0<n from (mem_Icc.mp hn').1).ne'
        have hc := Complex.cpow_ne_zero_iff.mpr (Or.inl hnc : (n:ℂ)≠0 ∨ criticalFactorPoint t=0)
        simp only [he,ne_eq,not_false_eq_true,ite_true,g,A,criticalRowAmplitude,criticalPrimeAtom]
        field_simp

theorem prime_row_abel (N p M : ℕ) (a : ℕ→ℂ) (t : ℝ) :
    (∑ n∈Icc 1 M,a n*(residueSign N p n*criticalPrimeAtom n t))=
      a M*signedMangoldtPrefix N p M t+
        ∑ m∈range M,(a m-a (m+1))*signedMangoldtPrefix N p m t := by
  induction M with
  | zero => simp [signedMangoldtPrefix]
  | succ m ih =>
    have h : signedMangoldtPrefix N p (m+1) t=signedMangoldtPrefix N p m t+residueSign N p (m+1)*criticalPrimeAtom (m+1) t := by
      exact sum_Icc_succ_top (by omega) _
    rw [sum_Icc_succ_top (by omega),ih,h,sum_range_succ]; ring

/-- The GRH bound applied on the original two reflected progressions,
with the joint variation of their actual midpoint coefficients. -/
theorem grh_reflected_weighted_bound {N M : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (hg : GRH N)
    (S : Finset ℕ) (hS : ∀ p∈S,0<p ∧ 2*p<N ∧ p.Coprime N) (w : ℕ→ℕ→ℂ)
    (hcut : ∀ p∈S,∀ j∈Icc 1 (M+1),M<j*N+p → w p j=0) {t K : ℝ}
    (hK : 1≤K) (hm : (3*M:ℕ)+1≤Real.exp K) (ht : 34*((N:ℝ)*(|t|+2))≤Real.exp K) :
    let A (p n : ℕ) := criticalRowAmplitude N M p (w p) t n
    ‖∑ p∈S,∑ j∈Icc 1 (M+1),w p j*((vonMangoldt (j*N+p)/Real.log (j*N+p:ℕ)-vonMangoldt (j*N-p)/Real.log (j*N-p:ℕ):ℝ):ℂ)‖≤
      (Real.sqrt 2*(sharpMangoldtConstant*K^5))*(rowCoefficientNorm S (fun p => A p M)+
        ∑ m∈range M,rowCoefficientNorm S (fun p => A p m-A p (m+1))) := by
  intro A
  let B := sharpMangoldtConstant*K^5
  have hB : 0≤B := by dsimp [B,sharpMangoldtConstant]; positivity
  have hpre (m : ℕ) (h : m≤M) (a : ℕ→ℂ) :
      ‖∑ p∈S,a p*signedMangoldtPrefix N p m t‖≤Real.sqrt 2*B*rowCoefficientNorm S a := by
    have hlo := Nat.mul_le_mul_left 3 h
    have hh := grh_prime_prefix_synthesis he hN hg S a hS hK ((add_le_add (Nat.cast_le.mpr hlo) le_rfl).trans hm) ht
    apply le_of_sq_le_sq _ (by dsimp [rowCoefficientNorm]; positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),rowCoefficientNorm,Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
    exact hh.trans_eq (by dsimp only [B]; ring)
  have hrow (p : ℕ) (hp : p∈S) := (reflected_mangoldt_row hN (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2 (w p) (hcut p hp) t).trans
    (prime_row_abel N p M (A p) t)
  rw [sum_congr rfl hrow,sum_add_distrib,sum_comm (s:=S) (t:=range M)]
  apply (norm_add_le ..).trans
  rw [mul_add,mul_sum]
  exact add_le_add (hpre M le_rfl _) ((norm_sum_le ..).trans (sum_le_sum fun m hm => hpre m (mem_range.mp hm).le _))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_mangoldt_row
#print axioms LiLiuRemoteSelberg.grh_reflected_weighted_bound

import RemoteShortColumnMean
import RemoteGrhReflectedRows

noncomputable section
open Finset ConditionalGoldbach Complex ArithmeticFunction LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate
namespace LiLiuRemoteSelberg

def meanPrefixCoeff (N : ℕ) (S : Finset ℕ) (a : ℕ→ℂ) (X t : ℝ) (e : ℕ×ℕ) :=
  shortRowSymbol N S a e.1*longColumnCoeff X (line 0 t) e.1

theorem full_column_prefix {N : ℕ} (χ : Character N) (X : ℝ) (s : ℂ) :
    (∑ n∈Icc 1 ⌊X⌋₊,longColumnCoeff X s n*χ n)=smoothedDirichletPolynomial χ X (1/2+s) := by
  let f (n : ℕ) := longColumnCoeff X s n*χ n
  have h0 : f 0=0 := by simp [f,longColumnCoeff,mangoldt]
  have he (m : ℕ) : (∑ n∈Icc 1 m,f n)=∑ n∈range (m+1),f n := by
    induction m with
    | zero => simp [h0]
    | succ m ih => rw [sum_Icc_succ_top (by omega),sum_range_succ,ih]
  change (∑ n∈Icc 1 ⌊X⌋₊,f n)=_
  rw [he]; apply sum_congr rfl fun n _ => ?_; dsimp only [f,longColumnCoeff]; ring

theorem signed_column_mellin {N : ℕ} [NeZero N] (he : Even N) (hn : 4≤N) (S : Finset ℕ) (a : ℕ→ℂ)
    (hs : ∀ p∈S,0<p ∧ 2*p<N ∧ p.Coprime N) (X t c v : ℝ) :
    ‖factorDirichletSum (rieszPrefixPairs X) (meanPrefixCoeff N S a X t) (line c v)‖≤
      rowCoefficientNorm S a*‖oddSample (fun χ : Character N => smoothedDirichletPolynomial χ X (1/2+line c (t+v)))‖ := by
  let T := Icc 1 ⌊X⌋₊
  let f := longColumnCoeff X (line c (t+v))
  have h (n : ℕ) (hn' : n∈T) :
      longColumnCoeff X (line 0 t) n*((n:ℂ)^(line c v))⁻¹=f n := by
    have hnc : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (show 0<n from (mem_Icc.mp hn').1).ne'
    have heq : -(1/2+line c (t+v))= -(1/2+line 0 t)+ -(line c v) := by simp [line]; ring
    simp only [f,longColumnCoeff,heq,Complex.cpow_add _ _ hnc,Complex.cpow_neg]; ring
  have hsum : factorDirichletSum (rieszPrefixPairs X) (meanPrefixCoeff N S a X t) (line c v)=
      ∑ n∈T,shortRowSymbol N S a n*f n := by
    simp only [factorDirichletSum,rieszPrefixPairs,Finset.sum_product,Finset.sum_singleton,meanPrefixCoeff,
      Nat.cast_one,Complex.one_cpow,inv_one,mul_one]
    apply sum_congr rfl fun n hn' => ?_; rw [mul_assoc,h n hn']
  rw [hsum,short_column_synthesis he hn S T a f]
  have hc := short_dual_mean he hn S hs a (fun χ : Character N => ∑ n∈T,f n*χ n)
  simpa only [T,f,full_column_prefix,rowCoefficientNorm] using hc

theorem signed_column_mass {N : ℕ} (S : Finset ℕ) (a : ℕ→ℂ) (hS : ∀ p∈S,p<N) {X : ℝ} (hX : 1<X) (t : ℝ) :
    (∑ e∈rieszPrefixPairs X,‖meanPrefixCoeff N S a X t e‖)≤(N:ℝ)*X^2*rowCoefficientNorm S a := by
  let A := rowCoefficientNorm S a
  have hA : 0≤A := Real.sqrt_nonneg _
  have hrow (n : ℕ) : ‖shortRowSymbol N S a n‖≤(N:ℝ)*A := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (g:=fun _ => A) (fun p hp => ?_)).trans
    · simp only [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card (fun p (hp : p∈S) => mem_range.mpr (hS p hp))).trans_eq (card_range N))) hA
    · rw [norm_mul]; apply (mul_le_of_le_one_right (norm_nonneg _) (by unfold residueSign; split_ifs <;> norm_num)).trans
      exact (Real.le_sqrt (norm_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))).mpr
        (single_le_sum (fun p _ => sq_nonneg ‖a p‖) hp)
  simp only [rieszPrefixPairs,Finset.sum_product,Finset.sum_singleton]
  have hterm (n : ℕ) (hn : n∈Icc 1 ⌊X⌋₊) : ‖meanPrefixCoeff N S a X t (n,1)‖≤((N:ℝ)*A)*X := by
    have hn₁ : (1:ℝ)≤n := by exact_mod_cast (mem_Icc.mp hn).1
    have hnX : (n:ℝ)≤X := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
    have hl := (longColumnCoeff_norm_le hX (s:=line 0 t) (by simp [line]) n).trans
      (div_le_self vonMangoldt_nonneg (by simpa using Real.sqrt_le_sqrt hn₁))
    rw [meanPrefixCoeff,norm_mul]
    exact mul_le_mul (hrow n) (hl.trans ((vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg _))).trans hnX)) (norm_nonneg _) (by positivity)
  apply (sum_le_sum hterm).trans
  simp only [sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0≤X)) (by positivity)).trans_eq (by dsimp only [A]; ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.full_column_prefix
#print axioms LiLiuRemoteSelberg.signed_column_mellin
#print axioms LiLiuRemoteSelberg.signed_column_mass

import RemotePrimeRatioMass
import RemotePrimePairEnergy

noncomputable section
open ConditionalGoldbach Finset Complex
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def primeRatioPairs (N H M : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x : ℕ × ℕ =>
    x.1.Prime ∧ x.2.Prime ∧ x.1≠x.2 ∧ (H*N<x.1 ∨ H*N<x.2) ∧
    ((x.1:ZMod N)=x.2 ∨ (x.1:ZMod N)=-(x.2:ZMod N)))

def ratioEntryCoeff (N : ℕ) (X : ℝ) (s v : ℂ) (x : ℕ × ℕ) : ℂ :=
  longColumnCoeff X s x.1 * conj (longColumnCoeff X v x.2) * residueSign N x.1 x.2

theorem prime_ratio_coeff_sq_mass_le {N H M : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (hM : N ≤ M) {X : ℝ} (hX : 1 < X) {s v : ℂ} (hs : 0 ≤ s.re) (hv : 0 ≤ v.re) :
    (∑ x ∈ primeRatioPairs N H M, ‖ratioEntryCoeff N X s v x‖^2) ≤
      12*(1+Real.log M)^6/(N:ℝ) := by
  classical
  let L := 1+Real.log M
  let A := Icc 1 M
  let P (n m : ℕ) := n < m ∧ ((m:ZMod N)=n ∨ (m:ZMod N)=-(n:ZMod N))
  let f (n m : ℕ) : ℝ := if P n m then 1/((n:ℝ)*m) else 0
  have hL : 0 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg M]
  have hf (n m : ℕ) : 0 ≤ f n m := by dsimp only [f]; split <;> positivity
  have hupper : ∑ n ∈ A, ∑ m ∈ A, f n m ≤ 6*L^2/(N:ℝ) := by
    simpa only [A,L,f,P,sum_filter] using prime_ratio_mass_le he hN hM
  have hboth :
      ∑ x ∈ A ×ˢ A, (f x.1 x.2 + f x.2 x.1) ≤ 12*L^2/(N:ℝ) := by
    rw [sum_add_distrib,sum_product,sum_product]
    change (∑ n ∈ A, ∑ m ∈ A, f n m)+(∑ n ∈ A, ∑ m ∈ A, f m n) ≤ _
    have hrev : (∑ n ∈ A, ∑ m ∈ A, f m n) = ∑ n ∈ A, ∑ m ∈ A, f n m := sum_comm
    rw [hrev]
    exact (add_le_add hupper hupper).trans_eq (by ring)
  have hcol {w : ℂ} (hw : 0 ≤ w.re) {n : ℕ} (hn : n ∈ A) :
      ‖longColumnCoeff X w n‖^2 ≤ L^2/(n:ℝ) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hl : mangoldt n ≤ L := by
      have h := Real.log_le_log hn' (by exact_mod_cast (mem_Icc.mp hn).2 : (n:ℝ)≤M)
      dsimp [L]
      linarith only [h,ArithmeticFunction.vonMangoldt_le_log (n:=n)]
    calc
      _ ≤ (L/Real.sqrt n)^2 := pow_le_pow_left₀ (norm_nonneg _) ((longColumnCoeff_norm_le hX hw n).trans
        (div_le_div_of_nonneg_right hl (Real.sqrt_nonneg _))) 2
      _ = _ := by rw [div_pow,Real.sq_sqrt hn'.le]
  have hpoint (x : ℕ×ℕ) (hx : x ∈ primeRatioPairs N H M) :
      ‖ratioEntryCoeff N X s v x‖^2 ≤ L^4*(f x.1 x.2 + f x.2 x.1) := by
    rcases x with ⟨n,m⟩
    obtain ⟨hi,_,_,hne,_,hclass⟩ := mem_filter.mp hx
    obtain ⟨hn,hm⟩ := mem_product.mp hi
    change (n:ZMod N)=m ∨ (n:ZMod N)=-(m:ZMod N) at hclass
    have hsign : ‖residueSign N n m‖ ≤ 1 := by unfold residueSign; split_ifs <;> norm_num
    have hcoef : ‖ratioEntryCoeff N X s v (n,m)‖^2 ≤ L^4*(1/((n:ℝ)*m)) := by
      rw [ratioEntryCoeff,norm_mul,norm_mul,Complex.norm_conj,mul_pow,mul_pow]
      calc
        _ ≤ (‖longColumnCoeff X s n‖^2 * ‖longColumnCoeff X v m‖^2) := by
          apply mul_le_of_le_one_right (by positivity)
          simpa using pow_le_pow_left₀ (norm_nonneg _) hsign 2
        _ ≤ (L^2/(n:ℝ))*(L^2/(m:ℝ)) := mul_le_mul (hcol hs hn) (hcol hv hm) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    apply hcoef.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 1/((n:ℝ)*m) ≤ f n m + f m n
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc : P n m := ⟨hlt,hclass.elim (fun h => Or.inl h.symm)
          (fun h => Or.inr (by rw [h,neg_neg]))⟩
      simpa only [f,ite_eq_left hc] using (le_add_of_nonneg_right (a:=1/((n:ℝ)*m)) (hf m n))
    · have hc : P m n := ⟨hgt,hclass⟩
      simpa only [f,ite_eq_left hc,mul_comm (m:ℝ) n] using
        (le_add_of_nonneg_left (a:=1/((n:ℝ)*m)) (hf n m))
  calc
    _ ≤ ∑ x ∈ primeRatioPairs N H M, L^4*(f x.1 x.2+f x.2 x.1) := sum_le_sum hpoint
    _ ≤ ∑ x ∈ A ×ˢ A, L^4*(f x.1 x.2+f x.2 x.1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ =>
        mul_nonneg (by positivity) (add_nonneg (hf ..) (hf ..)))
    _ ≤ L^4*(12*L^2/(N:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hboth (by positivity)
    _ = _ := by dsimp only [L]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prime_ratio_coeff_sq_mass_le

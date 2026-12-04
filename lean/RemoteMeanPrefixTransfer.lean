import RemoteSignedColumnMellin

noncomputable section
open Filter Finset ConditionalGoldbach Complex LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
namespace LiLiuRemoteSelberg

theorem mean_prefix_transfer {N m : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (S : Finset ℕ)
    (a : ℕ→ℂ) (hS : ∀ p∈S,0<p ∧ 2*p<N ∧ p.Coprime N) {X c H B : ℝ}
    (hX : 1<X) (hm : (m:ℝ)≤Real.sqrt X) (hc : 0<c) (hH : 0<H) (hB : 0≤B) (t : ℝ)
    (hcol : ∀ v : ℝ, |v|≤H → ‖oddSample (fun χ : Character N =>
      smoothedDirichletPolynomial χ X (1/2+line c (t+v)))‖≤B) :
    let x := (m:ℝ)+1/2
    ‖∑ p∈S,a p*signedMangoldtPrefix N p m t‖≤rowCoefficientNorm S a*
      ((1/(2*Real.pi))*(2*x^c*B)*(2*Real.log ((c+H)/c))+
        2*(X+1)*x^c/(Real.pi*H)*((N:ℝ)*X^2)) := by
  intro x
  let A := rowCoefficientNorm S a
  let P := rieszPrefixPairs X
  let F := meanPrefixCoeff N S a X t
  have hA : 0≤A := Real.sqrt_nonneg _
  have hx : 0<x := by dsimp [x]; positivity
  have hmx := hm.trans (Real.sqrt_le_self_iff.mpr (Or.inr hX.le))
  have hxK : x≤X+1 := by dsimp [x]; linarith
  have hmfl : m≤⌊X⌋₊ := Nat.le_floor hmx
  have hpair (e : ℕ×ℕ) (he : e∈P) : e.1∈Icc 1 ⌊X⌋₊ ∧ e.2=1 := by
    simpa only [P,rieszPrefixPairs,mem_product,mem_singleton] using he
  have hdiff := factor_half_integer_transfer P F m hc hH hxK
    (fun e he => ⟨(mem_Icc.mp (hpair e he).1).1,(hpair e he).2 ▸ Nat.zero_lt_one⟩)
    (fun e he => by rw [(hpair e he).2,mul_one]; exact (Nat.cast_le.mpr (mem_Icc.mp (hpair e he).1).2).trans ((Nat.floor_le (by linarith)).trans (by linarith)))
  have hsum : (∑ e∈P,(if e.1*e.2 ≤ m then F e else 0))=∑ p∈S,a p*signedMangoldtPrefix N p m t := by
    simp only [P,rieszPrefixPairs,Finset.sum_product,Finset.sum_singleton,mul_one,F,meanPrefixCoeff]
    rw [←sum_filter]
    have hh : (Icc 1 ⌊X⌋₊).filter (fun n => n ≤ m)=Icc 1 m := by ext n; simp [mem_Icc]; omega
    rw [hh]; simp only [shortRowSymbol,signedMangoldtPrefix,sum_mul,mul_sum]; rw [sum_comm]
    apply sum_congr rfl fun p _ => sum_congr rfl fun n hn => ?_
    have hw : smoothedPerronWeight X n=1 := ite_eq_left ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hm)
    simp only [longColumnCoeff,criticalPrimeAtom,criticalFactorPoint,line,Complex.ofReal_zero,zero_add,hw,Complex.ofReal_one,mul_one,Complex.cpow_neg,mangoldt]; ring
  rw [hsum] at hdiff
  have hpre := factor_contour_sup_bound P F hx hc hH.le (mul_nonneg hA hB) (fun v hv =>
    (signed_column_mellin he hN S a hS X t c v).trans (mul_le_mul_of_nonneg_left (hcol v hv) hA))
  have hmass := signed_column_mass (N:=N) S a (fun p hp => by have h := (hS p hp).2.1; omega) hX t
  have htri := norm_sub_le (factorContour P F x c H) (factorContour P F x c H-∑ p∈S,a p*signedMangoldtPrefix N p m t)
  rw [sub_sub_cancel] at htri
  apply htri.trans ((add_le_add hpre (hdiff.trans (mul_le_mul_of_nonneg_left hmass (by positivity : 0≤2*(X+1)*x^c/(Real.pi*H))))).trans_eq ?_)
  dsimp only [A]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.mean_prefix_transfer

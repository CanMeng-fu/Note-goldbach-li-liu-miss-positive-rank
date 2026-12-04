import RemoteFactorMellin

noncomputable section
open Finset MeasureTheory
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

/-- Summation by parts with an error-controlled Perron contour for every
prefix. The only twists left on the two factors use the same exponent. -/
theorem product_weight_contour_transfer (P : Finset (ℕ×ℕ)) (F : ℕ×ℕ→ℂ) (M : ℕ) (c H : ℝ)
    (A : ℕ→ℂ) (E : ℝ) (herr : ∀ m ≤ M,
      ‖factorContour P F ((m:ℝ)+1/2) c H-(∑ u∈P,if u.1*u.2 ≤ m then F u else 0)‖≤E) :
    let G (m : ℕ) := factorContour P F ((m:ℝ)+1/2) c H
    ‖(A M*G M+∑ m∈range M,(A m-A (m+1))*G m)-
      (∑ u∈P,if u.1*u.2≤M then A (u.1*u.2)*F u else 0)‖≤
      (‖A M‖+∑ m∈range M,‖A m-A (m+1)‖)*E := by
  intro G
  let S (m : ℕ) := ∑ u∈P,if u.1*u.2 ≤ m then F u else 0
  have ht (d n : ℕ) (z : ℂ) :
      (if d≤n then A d*z else 0)=A n*(if d≤n then z else 0)+
        ∑ m∈range n,(A m-A (m+1))*(if d ≤ m then z else 0) := by
    induction n with
    | zero => by_cases h : d=0 <;> simp [h]
    | succ n ih =>
      rw [sum_range_succ]
      by_cases h : d≤n
      · have hh : d≤n+1 := by omega
        simp only [h,hh,ite_true] at *; linear_combination ih
      · by_cases hh : d≤n+1
        · have he : d=n+1 := by omega
          simp only [h,hh,ite_false,ite_true,mul_zero,zero_add] at *
          rw [he] at ih ⊢; linear_combination ih
        · simp only [h,hh,ite_false,mul_zero,zero_add,add_zero] at *; exact ih
  have hs : (∑ u∈P,if u.1*u.2≤M then A (u.1*u.2)*F u else 0)=
      A M*S M+∑ m∈range M,(A m-A (m+1))*S m := by
    simp only [S,mul_sum]
    conv_rhs => enter [2]; rw [sum_comm]
    rw [←sum_add_distrib]
    exact sum_congr rfl fun u _ => ht _ _ _
  have he : (A M*G M+∑ m∈range M,(A m-A (m+1))*G m)-
      (A M*S M+∑ m∈range M,(A m-A (m+1))*S m) =
      A M*(G M-S M)+∑ m∈range M,(A m-A (m+1))*(G m-S m) := by
    simp only [mul_sub,sum_sub_distrib]; ring
  rw [hs,he]; apply (norm_add_le ..).trans
  rw [norm_mul,add_mul,sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (herr M le_rfl) (norm_nonneg _))
  apply (norm_sum_le ..).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (herr m (le_of_lt (mem_range.mp hm))) (norm_nonneg _)

theorem bounded_factor_mellin_row {N M p R U V : ℕ} (hn : 4≤N) (hp : 0<p) (hs : 2*p<N)
    (hcop : p.Coprime N) (w : ℕ→ℂ) (hcut : ∀ j∈Icc 1 (M+1), M<j*N+p → w j=0)
    {c H : ℝ} (hc : 0<c) (hH : 0<H) :
    let P := (Icc 1 M) ×ˢ (Icc 1 M)
    let T (u : ℕ×ℕ) := residueSign N p (u.1*u.2)*(boundedPair R U V u.1 u.2:ℂ)
    let K : ℝ := (M:ℝ)^2+M+1
    let A := factorRowAmplitude N M p w
    let G (m : ℕ) := factorContour P T ((m:ℝ)+1/2) c H
    let D (j : ℕ) := boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p)
    ‖(A M*G M+∑ m∈range M,(A m-A (m+1))*G m)-(∑ j∈Icc 1 (M+1),w j*(D j:ℂ))‖≤
      (‖A M‖+∑ m∈range M,‖A m-A (m+1)‖)*((2*K*K^c/(Real.pi*H))*(∑ u∈P,‖T u‖)) := by
  intro P T K A G D
  have hrow := bounded_factor_rectangular_sum (R:=R) (U:=U) (V:=V) hn hp hs hcop w hcut
  rw [←sum_product'] at hrow
  rw [show (∑ j∈Icc 1 (M+1),w j*(D j:ℂ))=∑ u∈P,if u.1*u.2≤M then A (u.1*u.2)*T u else 0 from hrow]
  apply product_weight_contour_transfer P T M c H A _ (fun m hm => ?_)
  have hx : (m:ℝ)+1/2≤K := by dsimp [K]; linarith only [show (m:ℝ)≤M by exact_mod_cast hm,sq_nonneg (M:ℝ)]
  have hg := factor_half_integer_transfer P T m hc hH hx
    (fun a ha => ⟨(mem_Icc.mp (mem_product.mp ha).1).1,(mem_Icc.mp (mem_product.mp ha).2).1⟩)
    (fun a ha => by
      have hmul := Nat.mul_le_mul (mem_Icc.mp (mem_product.mp ha).1).2 (mem_Icc.mp (mem_product.mp ha).2).2
      have hh : ((a.1*a.2:ℕ):ℝ)≤(M:ℝ)^2 := by simpa [sq] using (Nat.cast_le.mpr hmul : ((a.1*a.2:ℕ):ℝ)≤(M*M:ℕ))
      exact hh.trans (by dsimp [K]; linarith only [Nat.cast_nonneg (α:=ℝ) M]))
  have hpow := Real.rpow_le_rpow (show (0:ℝ) ≤ m+1/2 by positivity) hx hc.le
  apply hg.trans; gcongr

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.product_weight_contour_transfer
#print axioms LiLiuRemoteSelberg.bounded_factor_mellin_row

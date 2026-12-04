import RemoteSeparableHyperbola

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

/-- A bounded-variation weight of the product can be inserted at a cost
of its variation and a single logarithm, uniformly in both factor ranges. -/
theorem separable_product_variation {I J : Finset ℕ} {T : ℕ→ℕ→ℂ} {C : ℝ}
    (hc : SeparableBound I J T C) (w M : ℕ) (hM : M+1<2^w) (hI : ∀ i∈I,i<2^w)
    (hJ : ∀ j∈J,0<j) (f : ℕ→ℂ) :
    ‖∑ i∈I,∑ j∈J,if i*j≤M then f (i*j)*T i j else 0‖≤
      (‖f M‖+∑ m∈range M,‖f m-f (m+1)‖)*((w:ℝ)*C) := by
  let S (m : ℕ) := ∑ i∈I,∑ j∈J,if i*j ≤ m then T i j else 0
  have hS (m : ℕ) (hm : m≤M) : ‖S m‖≤(w:ℝ)*C := separable_product_cut hc w m (by omega) hI hJ
  have term (n d : ℕ) : (if d≤n then f d else 0)=
      f n*(if d≤n then 1 else 0)+(∑ m∈range n,(f m-f (m+1))*(if d ≤ m then 1 else 0)) := by
    induction n with
    | zero =>
      by_cases h : d=0 <;> simp [h]
    | succ n ih =>
      rw [sum_range_succ]
      by_cases h : d≤n
      · have hh : d≤n+1 := by omega
        simp only [h,hh,ite_true,mul_one] at *; linear_combination ih
      · by_cases hh : d≤n+1
        · have he : d=n+1 := by omega
          simp only [h,hh,ite_false,ite_true,mul_one,mul_zero,zero_add] at *
          rw [he] at ih ⊢; linear_combination ih
        · simp only [h,hh,ite_false,mul_zero,zero_add,add_zero] at *; exact ih
  have heq : (∑ i∈I,∑ j∈J,if i*j≤M then f (i*j)*T i j else 0)=
      f M*S M+∑ m∈range M,(f m-f (m+1))*S m := by
    simp only [S,mul_sum]
    conv_rhs =>
      enter [2]; rw [sum_comm]
    rw [←sum_add_distrib]
    apply sum_congr rfl fun i _ => ?_
    rw [sum_comm,←sum_add_distrib]
    apply sum_congr rfl fun j _ => ?_
    have hx := congrArg (fun x : ℂ => x*T i j) (term M (i*j))
    simpa only [ite_mul,one_mul,zero_mul,add_mul,sum_mul,mul_assoc] using hx
  rw [heq]
  apply (norm_add_le ..).trans
  rw [norm_mul,add_mul,sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (hS M le_rfl) (norm_nonneg _))
  apply (norm_sum_le ..).trans
  apply sum_le_sum fun m hm => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hS m (le_of_lt (mem_range.mp hm))) (norm_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.separable_product_variation

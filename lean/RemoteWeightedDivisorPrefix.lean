import RemoteDivisorImbalance

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

private theorem prefix_telescope (u : ℕ→ℝ) (J : ℕ) :
    ∑ j∈Icc 1 J,(u j-u (j+1))=u 1-u (J+1) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_Icc_succ_top (by omega),ih]; ring

private theorem monotone_prefix_bound (d u : ℕ→ℝ) {B : ℝ} (hB : 0≤B)
    (hp : ∀ J, |∑ j∈Icc 1 J,d j|≤B) (hu : ∀ j, 1≤j → 0≤u (j+1) ∧ u (j+1)≤u j)
    (h1 : 0≤u 1) (J : ℕ) : |∑ j∈Icc 1 J,d j*u j|≤B*u 1 := by
  let P (j : ℕ) := ∑ i∈Icc 1 j,d i
  have he (k : ℕ) : (∑ j∈Icc 1 (k+1),d j*u j)=P (k+1)*u (k+1)+∑ j∈Icc 1 k,P j*(u j-u (j+1)) := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega),ih,sum_Icc_succ_top (by omega)]
      have hP : P (k+1+1)=P (k+1)+d (k+1+1) := sum_Icc_succ_top (by omega) _
      rw [hP]; ring
  cases J with
  | zero => simpa using mul_nonneg hB h1
  | succ k =>
    have hnon : 0≤u (k+1) := by cases k with | zero => exact h1 | succ k => exact (hu _ (by omega)).1
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hnon]
    have hsum := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=Icc 1 k) (f:=fun j => |P j*(u j-u (j+1))|)
      (g:=fun j => B*(u j-u (j+1))) (fun j hj => by
        have h := sub_nonneg.mpr (hu j (mem_Icc.mp hj).1).2
        rw [abs_mul,abs_of_nonneg h]
        exact mul_le_mul_of_nonneg_right (hp j) h))
    rw [←mul_sum,prefix_telescope] at hsum
    linarith only [mul_le_mul_of_nonneg_right (hp (k+1)) hnon,hsum]

/-- The two endpoint weights are allowed to differ. Monotonicity and
interlacing bound their combined oscillation by the first left-endpoint weight. -/
theorem reflected_weighted_prefix (a b u v : ℕ→ℝ) {B : ℝ} (hB : 0≤B)
    (hp : ∀ J, |∑ j∈Icc 1 J,(a j-b j)|≤B)
    (ha : ∀ j,1≤j → 0≤a j ∧ a j≤1)
    (hu : ∀ j,1≤j → 0≤u j ∧ u (j+1)≤v j ∧ v j≤u j) (J : ℕ) :
    |∑ j∈Icc 1 J,(a j*v j-b j*u j)|≤(B+1)*u 1 := by
  have hbase := monotone_prefix_bound (fun j => a j-b j) u hB hp
    (fun j hj => ⟨(hu (j+1) (by omega)).1,(hu j hj).2.1.trans (hu j hj).2.2⟩) (hu 1 le_rfl).1 J
  have hstep : |∑ j∈Icc 1 J,a j*(u j-v j)|≤u 1 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun j => u j-u (j+1)) fun j hj => ?_).trans
    · rw [prefix_telescope]; linarith only [(hu (J+1) (by omega)).1]
    obtain ⟨_,hv,hw⟩ := hu j (mem_Icc.mp hj).1
    rw [abs_mul,abs_of_nonneg (ha j (mem_Icc.mp hj).1).1,abs_of_nonneg (sub_nonneg.mpr hw)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hw) (ha j (mem_Icc.mp hj).1).2).trans (by linarith only [hv])
  have he (j : ℕ) : a j*v j-b j*u j=(a j-b j)*u j-a j*(u j-v j) := by ring
  simp_rw [he,sum_sub_distrib]
  exact (abs_sub ..).trans ((add_le_add hbase hstep).trans_eq (by ring))

theorem reflected_divisor_inverse_log {N p d : ℕ} (hd : 0<d) (hp : p.Coprime N)
    (hs : 2*p<N) (hN : 4≤N) (J : ℕ) :
    |∑ j∈Icc 1 J,(divisorFlag d (j*N+p)/Real.log (j*N+p:ℕ)-divisorFlag d (j*N-p)/Real.log (j*N-p:ℕ))|
      ≤ 2/Real.log (N-p:ℕ) := by
  let w (n : ℕ) := (Real.log n)⁻¹
  have hmono {m n : ℕ} (hm : 1 < m) (hmn : m ≤ n) : w n ≤ w m := by
    exact inv_anti₀ (Real.log_pos (by exact_mod_cast hm)) (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmn))
  have hb := reflected_weighted_prefix
    (fun j => divisorFlag d (j*N+p)) (fun j => divisorFlag d (j*N-p))
    (fun j => w (j*N-p)) (fun j => w (j*N+p)) zero_le_one (reflected_divisor_prefix hd hp (by omega))
    (fun j _ => by unfold divisorFlag; split_ifs <;> norm_num) (fun j hj => by
      have hNj := le_mul_of_one_le_left (Nat.zero_le N) hj
      have hnm : 1<j*N-p := by omega
      refine ⟨(inv_pos.mpr (Real.log_pos (by exact_mod_cast hnm))).le,?_,hmono hnm (by omega)⟩
      apply hmono (by omega : 1<j*N+p)
      rw [Nat.succ_mul]; omega) J
  simpa only [w,one_mul,one_add_one_eq_two,div_eq_mul_inv] using hb

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_weighted_prefix
#print axioms LiLiuRemoteSelberg.reflected_divisor_inverse_log

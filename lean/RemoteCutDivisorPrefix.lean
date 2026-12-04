import RemoteWeightedDivisorPrefix

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def cutDivisorFlag (d Y n : ℕ) : ℝ := if Y<n then divisorFlag d n else 0

/-- A hard lower endpoint can be different for each factor. It adds at most
one crossing shift and a second prefix of the underlying divisor test. -/
theorem cut_divisor_prefix {d N p : ℕ} (hd : 0<d) (hp : p.Coprime N) (hs : 2*p<N) (Y J : ℕ) :
    |∑ j∈Icc 1 J,(cutDivisorFlag d Y (j*N+p)-cutDivisorFlag d Y (j*N-p))|≤3 := by
  classical
  let b := (Y+p)/N
  let U := Icc 1 J
  let drow (j : ℕ) := divisorFlag d (j*N+p)-divisorFlag d (j*N-p)
  let C := U.filter (fun j => j≤b ∧ Y<j*N+p)
  have hn : 0<N := by omega
  have htest (j : ℕ) (hj : j∈U) : j≤b ↔ j*N-p≤Y := by
    have hbase := le_mul_of_one_le_left (Nat.zero_le N) (mem_Icc.mp hj).1
    change j≤(Y+p)/N ↔ _
    rw [Nat.le_div_iff_mul_le hn]; omega
  have hsub (j : ℕ) (hj : j∈U) :
      cutDivisorFlag d Y (j*N+p)-cutDivisorFlag d Y (j*N-p) =
        drow j-(if j≤b then drow j else 0)+(if j≤b ∧ Y<j*N+p then divisorFlag d (j*N+p) else 0) := by
    by_cases h : j≤b
    · simp only [cutDivisorFlag,ite_eq_right (not_lt.mpr ((htest j hj).mp h)),h,true_and,ite_true,sub_self,zero_add,sub_zero]
    · have hm := lt_of_not_ge (mt (htest j hj).mpr h)
      have hh : Y<j*N+p := by omega
      simp [h,hm,hh,cutDivisorFlag,drow]
  have hI : U.filter (fun j => j≤b)=Icc 1 (min J b) := by ext j; simp [U,le_min_iff,and_assoc]
  have hC : C.card≤1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj,hjcut,hjp⟩ := mem_filter.mp hj
    obtain ⟨hk,hkcut,hkp⟩ := mem_filter.mp hk
    have hb₁ := (htest j hj).mp hjcut
    have hb₂ := (htest k hk).mp hkcut
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hh := Nat.mul_le_mul_right N (show j+1≤k by omega)
      rw [Nat.succ_mul] at hh; omega
    · have hh := Nat.mul_le_mul_right N (show k+1≤j by omega)
      rw [Nat.succ_mul] at hh; omega
  have hmass : |∑ j∈C,divisorFlag d (j*N+p)|≤1 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) fun j _ => by unfold divisorFlag; split_ifs <;> norm_num).trans
    simpa using (show (C.card:ℝ)≤1 by exact_mod_cast hC)
  have ha : |∑ j∈U,drow j|≤1 := reflected_divisor_prefix hd hp (by omega) J
  have hb : |∑ j∈Icc 1 (min J b),drow j|≤1 := reflected_divisor_prefix hd hp (by omega) _
  change |∑ j∈U,_|≤_
  rw [sum_congr rfl hsub,sum_add_distrib,sum_sub_distrib,←sum_filter,←sum_filter,hI]
  have hw := abs_sub (∑ j∈U,drow j) (∑ j∈Icc 1 (min J b),drow j)
  change |(_-_)+∑ j∈C,divisorFlag d (j*N+p)|≤_
  exact (abs_add_le ..).trans (by linarith only [ha,hb,hmass,hw])

theorem cut_divisor_inverse_log {N p d : ℕ} (hd : 0<d) (hp : p.Coprime N) (hs : 2*p<N)
    (hN : 4≤N) (Y J : ℕ) :
    |∑ j∈Icc 1 J,(cutDivisorFlag d Y (j*N+p)/Real.log (j*N+p:ℕ)-cutDivisorFlag d Y (j*N-p)/Real.log (j*N-p:ℕ))|
      ≤ 4/Real.log (N-p:ℕ) := by
  let w (n : ℕ) := (Real.log n)⁻¹
  have hmono {m n : ℕ} (hm : 1 < m) (hmn : m≤n) : w n ≤ w m := by
    exact inv_anti₀ (Real.log_pos (by exact_mod_cast hm)) (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmn))
  have hb := reflected_weighted_prefix
    (fun j => cutDivisorFlag d Y (j*N+p)) (fun j => cutDivisorFlag d Y (j*N-p))
    (fun j => w (j*N-p)) (fun j => w (j*N+p)) (by norm_num : (0:ℝ)≤3) (cut_divisor_prefix hd hp hs Y)
    (fun j _ => by unfold cutDivisorFlag divisorFlag; split_ifs <;> norm_num) (fun j hj => by
      have hNj := le_mul_of_one_le_left (Nat.zero_le N) hj
      have hnm : 1<j*N-p := by omega
      refine ⟨(inv_pos.mpr (Real.log_pos (by exact_mod_cast hnm))).le,?_,hmono hnm (by omega)⟩
      apply hmono (by omega : 1<j*N+p)
      rw [Nat.succ_mul]; omega) J
  simpa only [w,one_mul,show (3:ℝ)+1=4 by norm_num,div_eq_mul_inv] using hb

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.cut_divisor_prefix
#print axioms LiLiuRemoteSelberg.cut_divisor_inverse_log

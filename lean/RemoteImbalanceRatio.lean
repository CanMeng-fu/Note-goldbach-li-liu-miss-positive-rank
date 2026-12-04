import RemoteImbalanceGap

noncomputable section
namespace LiLiuRemoteSelberg

/-- A logarithmic gap below log two places the cross-products within a
factor of two. The conductor cancels from the gap. -/
theorem imbalance_cross_le_twice_of_gap {N p j q k : ℕ} (hN : 0 < N) (hp : 0 < p)
    (hj : 0 < j) (hq : 0 < q) (hk : 0 < k)
    (hgap : |imbalanceFreq N (p,j) - imbalanceFreq N (q,k)| < Real.log 2) :
    j*q ≤ 2*(k*p) := by
  have hnN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hnp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hnj : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hnq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hnk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h := (abs_lt.mp hgap).2
  simp only [imbalanceFreq,Nat.cast_mul,Real.log_mul hnj hnN,Real.log_mul hnk hnN] at h
  have hlog : Real.log ((j:ℝ)*q) < Real.log (2*((k:ℝ)*p)) := by
    rw [Real.log_mul hnj hnq, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero hnk hnp),
      Real.log_mul hnk hnp]
    linarith only [h]
  have h₁ := Real.exp_lt_exp.mpr hlog
  have hjq : 0 < (j:ℝ)*q := mul_pos (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr hq)
  have hkp : 0 < 2*((k:ℝ)*p) := mul_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hp))
  rw [Real.exp_log hjq,Real.exp_log hkp] at h₁
  exact_mod_cast h₁.le

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.imbalance_cross_le_twice_of_gap

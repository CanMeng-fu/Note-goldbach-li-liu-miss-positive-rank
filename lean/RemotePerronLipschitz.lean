import RemoteEqualShiftPhase

noncomputable section
open ConditionalGoldbach

namespace LiLiuRemoteSelberg

private theorem perron_eq_clip {X : ℝ} (hX : 1 < X) {n : ℕ} (hn : 0 < n) :
    smoothedPerronWeight X n =
      min (max ((Real.log X - Real.log n) / (Real.log X / 2)) 0) 1 := by
  have hp := Real.log_pos hX
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hX' : 0 < X := by linarith
  have hlog := Real.log_sqrt hX'.le
  unfold smoothedPerronWeight
  split_ifs with h₁ h₂
  · have ht := Real.log_le_log hn' h₁
    rw [hlog] at ht
    have h : 1 ≤ (Real.log X-Real.log n)/(Real.log X/2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact (min_eq_right (h.trans (le_max_left _ _))).symm
  · rw [Real.log_div hX'.ne' hn'.ne',hlog]
    have h := smoothedPerronWeight_nonneg_le_one hX n
    simp only [smoothedPerronWeight,ite_eq_right h₁,ite_eq_left h₂,
      Real.log_div hX'.ne' hn'.ne',hlog] at h
    rw [max_eq_left h.1,min_eq_left h.2]
  · have ht := Real.log_le_log hX' (le_of_not_ge h₂)
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))]
    norm_num

theorem perron_weight_log_lipschitz {X : ℝ} (hX : 1 < X) (hlog : 1 ≤ Real.log X)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    |smoothedPerronWeight X m - smoothedPerronWeight X n| ≤ 2*|Real.log m-Real.log n| := by
  rw [perron_eq_clip hX hm,perron_eq_clip hX hn]
  have hclip (a b : ℝ) : |min a 1-min b 1| ≤ |a-b| := by
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (a-b))] using abs_min_sub_min_le_max a 1 b 1
  apply (hclip ..).trans
  apply (abs_max_sub_max_le_abs ..).trans
  rw [←sub_div,show Real.log X-Real.log m-(Real.log X-Real.log n) = -(Real.log m-Real.log n) by ring,
    abs_div,abs_neg,abs_of_pos (half_pos (Real.log_pos hX))]
  apply (div_le_iff₀ (half_pos (Real.log_pos hX))).mpr
  linarith only [mul_le_mul_of_nonneg_left hlog (abs_nonneg (Real.log m-Real.log n))]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.perron_weight_log_lipschitz

import RemoteFrozenModelGain

open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Exponential decay of rate greater than two eventually costs an arbitrarily
small fraction of the frozen model gain. -/
theorem eventually_exp_le_modelGain {b C η : ℝ} (hb : 2 < b) (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ c : ℝ in atTop, C * Real.exp (-b*c) ≤ η * modelGain c := by
  let d := b-2
  have hd : 0 < d := sub_pos.mpr hb
  have ht : Tendsto (fun c : ℝ => c^2 * Real.exp (-d*c)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℕ) d hd
  have hthreshold : 0 < η * Real.exp (-2) / (128*C) := by positivity
  filter_upwards [ht.eventually_le_const hthreshold, eventually_gt_atTop (0:ℝ)] with c hlim hc
  have hsplit : Real.exp (-b*c) = Real.exp (-d*c) * Real.exp (-c)^2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [d]
    ring
  have hgain : η * modelGain c =
      (η * Real.exp (-2) / (128*c^2)) * Real.exp (-c)^2 := by
    unfold modelGain
    field_simp
    ring
  rw [hsplit, ← mul_assoc, hgain]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (le_div_iff₀ (show 0 < 128*c^2 by positivity)).2
  have h := (le_div_iff₀ (show 0 < 128*C by positivity)).mp hlim
  linarith only [h]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_exp_le_modelGain

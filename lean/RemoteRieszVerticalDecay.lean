import RemoteUniformLogDerivative

open ConditionalGoldbach Set

namespace LiLiuRemotePole

private theorem shifted_height_log {N : ℕ} (hN : 4 ≤ N) (t₀ v : ℝ) :
    Real.log (34*((N:ℝ)*(|t₀+v|+2))) ≤
      Real.log (34*((N:ℝ)*(|t₀|+2))) + |v| := by
  let X := 34*((N:ℝ)*(|t₀|+2))
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : |t₀+v|+2 ≤ (|t₀|+2)*(1+|v|) := by
    nlinarith only [abs_add_le t₀ v,abs_nonneg v,mul_nonneg (abs_nonneg t₀) (abs_nonneg v)]
  have hbound : 34*((N:ℝ)*(|t₀+v|+2)) ≤ X*(1+|v|) := calc
    _ ≤ 34*((N:ℝ)*((|t₀|+2)*(1+|v|))) := by gcongr
    _ = _ := by dsimp [X]; ring
  have hX : 0 < X := by dsimp [X]; positivity
  have hv : 0 < 1+|v| := by positivity
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_mul hX.ne' hv.ne'] at hlog
  have hsmall : Real.log (1+|v|) ≤ |v| := by linarith only [Real.log_le_sub_one_of_pos hv]
  exact hlog.trans (add_le_add (le_refl (Real.log X)) hsmall)

private theorem base_log_nonneg {N : ℕ} (hN : 4 ≤ N) (t₀ : ℝ) :
    0 ≤ Real.log (34*((N:ℝ)*(|t₀|+2))) := by
  apply Real.log_nonneg
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  nlinarith only [hn,mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (abs_nonneg t₀)]

/-- A linear envelope in the integration variable for a vertical shift of the log derivative. -/
theorem logDerivative_vertical_growth {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hGRH : GRH N) (χ : Character N) (hχ : χ ≠ 1)
    {σ : ℝ} (hσ : σ ∈ Icc δ 1) (t₀ v : ℝ) :
    ‖logDerivative χ (line σ (t₀+v))‖ ≤
      (112/δ^2)*(Real.log (34*((N:ℝ)*(|t₀|+2)))+1)*(1+|v|) := by
  have h := logDerivative_disk_explicit hδ (hσ.1.trans hσ.2) hN hGRH χ hχ hσ (t₀+v)
  have hlog := shifted_height_log hN t₀ v
  rw [mul_assoc]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hlog.trans
  nlinarith only [mul_nonneg (base_log_nonneg hN t₀) (abs_nonneg v)]

/-- Subtracting a fixed log derivative on the same strip doubles the envelope constant. -/
theorem logDerivative_sub_vertical_growth {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hGRH : GRH N) (χ : Character N) (hχ : χ ≠ 1)
    {σ τ : ℝ} (hσ : σ ∈ Icc δ 1) (hτ : τ ∈ Icc δ 1) (t₀ v : ℝ) :
    ‖logDerivative χ (line σ (t₀+v)) - logDerivative χ (line τ t₀)‖ ≤
      (224/δ^2)*(Real.log (34*((N:ℝ)*(|t₀|+2)))+1)*(1+|v|) := by
  let B := (112/δ^2)*(Real.log (34*((N:ℝ)*(|t₀|+2)))+1)
  have hB : 0 ≤ B := by
    have := base_log_nonneg hN t₀
    dsimp [B]
    positivity
  have ha := logDerivative_vertical_growth hδ hN hGRH χ hχ hσ t₀ v
  have hb := logDerivative_vertical_growth hδ hN hGRH χ hχ hτ t₀ 0
  simp only [add_zero,abs_zero,mul_one] at hb
  have hb' : ‖logDerivative χ (line τ t₀)‖ ≤ B*(1+|v|) :=
    hb.trans (le_mul_of_one_le_right hB (by linarith [abs_nonneg v]))
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ B*(1+|v|) + B*(1+|v|) := add_le_add ha hb'
    _ = _ := by dsimp [B]; ring

end LiLiuRemotePole

#print axioms LiLiuRemotePole.logDerivative_vertical_growth
#print axioms LiLiuRemotePole.logDerivative_sub_vertical_growth

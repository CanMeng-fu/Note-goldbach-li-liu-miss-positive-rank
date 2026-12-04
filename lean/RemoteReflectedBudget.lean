import RemoteShiftGradientMass

open Filter

namespace LiLiuRemoteSelberg

theorem eventually_reflected_budget {D H h a : ℝ} (hD : 1≤D) (hH : 0≤H)
    (hh : 0<h) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ r : ℕ, (r:ℝ)≤2*L^2 →
        256*(1+H*L)*((D+3)*L)^2*(r:ℝ)^2*((A:ℝ)/N)^(3/2:ℝ) ≤ a := by
  let C := 1024*(1+H)*(D+3)^2
  have hC : 0<C := by dsimp only [C]; positivity [zero_lt_one.trans_le hD]
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop 1,
    (tendsto_shift_gradient_log_mul 7 hh).eventually_le_const (div_pos ha hC)] with N hL hsmall
  intro L A r hr
  let R := ((A:ℝ)/N)^(3/2:ℝ)
  change 1≤L at hL
  change L^7*R ≤ a/C at hsmall
  have hR : 0≤R := Real.rpow_nonneg (by positivity) _
  have hlinear : 1+H*L ≤ (1+H)*L := by linarith only [hL]
  have hr2 := pow_le_pow_left₀ (Nat.cast_nonneg r : (0:ℝ)≤r) hr 2
  calc
    _ ≤ 256*((1+H)*L)*((D+3)*L)^2*(2*L^2)^2*R := by
      apply mul_le_mul_of_nonneg_right _ hR
      apply mul_le_mul _ hr2 (sq_nonneg _) (by positivity [zero_lt_one.trans_le hL])
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlinear (by norm_num)) (sq_nonneg _)
    _ = (L^7*R)*C := by dsimp only [C]; ring
    _ ≤ a := (le_div_iff₀ hC).mp hsmall

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_reflected_budget

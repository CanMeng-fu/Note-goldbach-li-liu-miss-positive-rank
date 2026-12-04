import SelectedMirrorRank

namespace LiLiuSelectedMirror
open Filter MeasureTheory LiLiuPositiveRank

theorem full_rank_threshold_below_frozen (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log N)^2⌋₊
      C*LiLiuPositiveRank.singularSeries N / budget k <
        LiLiuPositiveRank.singularSeries N / (4*Real.sqrt (budget k)) := by
  by_cases hc : 0 < C
  · let a := Real.exp 2/(2*Real.pi)
    let b := a*256*(∫ v : ℝ, deriv mirrorProfile v^2)/(∫ v : ℝ, mirrorProfile v^2)
    have ap : 0 < a := by dsimp [a]; positivity
    have bp : 0 < b := div_pos (mul_pos (mul_pos ap (by norm_num)) mirror_energy_pos) mirror_mass_pos
    have hlog : Tendsto (fun N : ℕ => ⌊(Real.log N)^2⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    obtain ⟨K,hK⟩ := exists_nat_gt ((4*C)^2/b+1)
    filter_upwards [hlog.eventually_ge_atTop K] with N hn
    intro k
    have kk : K ≤ k := hn.trans (le_max_right ..)
    have kb : (4*C)^2/b+1 < (k:ℝ) := hK.trans_le (by exact_mod_cast kk)
    have kp : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from le_max_left ..)
    have kr : (4*C)^2 < (k:ℝ)*b := (div_lt_iff₀ bp).mp (by linarith only [kb])
    have ksq := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith) bp.le
    have ide : budget k = a+b*(k:ℝ)^2 := by dsimp [a,b,budget]; ring
    have big : (4*C)^2 < budget k := by rw [ide]; nlinarith only [ap,kr,ksq]
    have root := Real.sq_sqrt (budget_pos k).le
    have rp := Real.sqrt_pos.mpr (budget_pos k)
    have cr : 4*C < Real.sqrt (budget k) := by nlinarith
    obtain ⟨σ₀,hp,h⟩ := frozen_product_and_floor.2
    have pos := hp.trans_le (h N)
    apply (div_lt_div_iff₀ (budget_pos k) (mul_pos (by norm_num) rp)).mpr
    nlinarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right cr rp) pos,
      congrArg (fun y : ℝ => LiLiuPositiveRank.singularSeries N*y) root]
  · filter_upwards with N
    intro k
    obtain ⟨σ₀,p,f⟩ := frozen_product_and_floor.2
    have h := p.trans_le (f N)
    exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) h.le)
      (budget_pos k).le).trans_lt (div_pos h (mul_pos (by norm_num) (Real.sqrt_pos.mpr (budget_pos k))))

end LiLiuSelectedMirror

#print axioms LiLiuSelectedMirror.full_rank_threshold_below_frozen

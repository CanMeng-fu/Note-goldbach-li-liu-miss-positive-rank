import RemoteHeightWindow

noncomputable section
open Complex MeasureTheory

namespace LiLiuRemoteSelberg

/-- Inside a quarter radian of total phase variation, the normalized
exponential average has norm at least one half. -/
theorem heightWindow_near_lower {T w : ℝ} (hT : 0<T) (hw : T*|w|≤1/4) :
    1/2 ≤ ‖heightWindow T w‖ := by
  have hI : ‖∫ x in (0:ℝ)..T, (heightPhase w x-1)‖ ≤ (1/2:ℝ)*|T-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hT.le] at hx
    have harg : ‖(w:ℂ)*I*(x:ℂ)‖ ≤ 1/4 := by
      simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)).trans hw
    exact (Complex.norm_exp_sub_one_le (harg.trans (by norm_num))).trans (by linarith only [harg])
  have hc : Continuous (heightPhase w) := by unfold heightPhase; fun_prop
  have ha : heightWindow T w-1 = (∫ x in (0:ℝ)..T, (heightPhase w x-1))/(T:ℂ) := by
    rw [heightWindow,intervalIntegral.integral_sub (hc.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..)]
    simp only [intervalIntegral.integral_const,sub_zero,Complex.real_smul,mul_one,sub_div]
    rw [div_self (by exact_mod_cast hT.ne' : (T:ℂ)≠0)]
  have hdist : ‖heightWindow T w-1‖ ≤ 1/2 := by
    rw [ha,norm_div,Complex.norm_real,Real.norm_of_nonneg hT.le,div_le_iff₀ hT]
    simpa only [sub_zero,abs_of_pos hT] using hI
  have htri := norm_sub_le (heightWindow T w) (heightWindow T w-1)
  rw [sub_sub_cancel,norm_one] at htri
  linarith only [hdist,htri]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.heightWindow_near_lower

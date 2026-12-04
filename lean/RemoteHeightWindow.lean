import RemoteHeightMean

noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def heightWindow (T w : ℝ) : ℂ :=
  (∫ x in (0:ℝ)..T, heightPhase w x)/(T:ℂ)

@[simp] theorem heightWindow_zero {T : ℝ} (hT : 0<T) : heightWindow T 0 = 1 := by
  simp [heightWindow,heightPhase,hT.ne']

theorem heightWindow_norm_le_one {T : ℝ} (hT : 0<T) (w : ℝ) : ‖heightWindow T w‖ ≤ 1 := by
  rw [heightWindow,norm_div,Complex.norm_real,Real.norm_of_nonneg hT.le,div_le_one hT]
  have h : ‖∫ x in (0:ℝ)..T, heightPhase w x‖ ≤ 1*|T-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    simp [heightPhase,Complex.norm_exp]
  simpa [abs_of_pos hT] using h

theorem heightWindow_norm_le {T w : ℝ} (hT : 0<T) (hw : w≠0) :
    ‖heightWindow T w‖ ≤ 2/(T*|w|) := by
  have hc : (w:ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) I_ne_zero
  have hnum : ‖∫ x in (0:ℝ)..T, heightPhase w x‖ ≤ 2/|w| := by
    simp only [heightPhase,integral_exp_mul_complex hc,ofReal_zero,mul_zero,exp_zero,norm_div,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    have hh := norm_sub_le (Complex.exp ((w:ℂ)*I*(T:ℂ))) 1
    norm_num [Complex.norm_exp] at hh
    exact hh
  rw [heightWindow,norm_div,Complex.norm_real,Real.norm_of_nonneg hT.le,mul_comm T,← div_div]
  exact div_le_div_of_nonneg_right hnum hT.le

/-- Averaging over two independent heights in the same interval gives a real
nonnegative frequency factor. -/
theorem heightWindow_double_integral {T : ℝ} (hT : 0<T) (w : ℝ) :
    (∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, heightPhase w (u-v)) =
      (T:ℂ)^2 * ((‖heightWindow T w‖^2:ℝ):ℂ) := by
  have hp (u v : ℝ) : heightPhase w (u-v) = heightPhase w u * conj (heightPhase w v) := by
    simp only [heightPhase,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      ←Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  have hc : (∫ v in (0:ℝ)..T, conj (heightPhase w v)) = conj (∫ v in (0:ℝ)..T, heightPhase w v) := by
    simp only [intervalIntegral,integral_conj,map_sub]
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  simp_rw [hp,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,hc,Complex.ofReal_pow,←Complex.mul_conj',heightWindow,
    map_div₀,Complex.conj_ofReal]
  field_simp

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.heightWindow_zero
#print axioms LiLiuRemoteSelberg.heightWindow_norm_le_one
#print axioms LiLiuRemoteSelberg.heightWindow_norm_le
#print axioms LiLiuRemoteSelberg.heightWindow_double_integral

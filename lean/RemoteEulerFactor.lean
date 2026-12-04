import Mathlib

namespace LiLiuRemoteEuler

/-- The local correction polynomial in the variable `z = p ^ (-s)`. -/
noncomputable def localFactor (N p : ℕ) (z : ℝ) : ℝ :=
  if p = 2 ∨ p ∣ N then 1 - z / p
  else (1 - z / p) * (1 + z / ((p : ℝ) - 2))

theorem good_expansion {N p : ℕ} (hp : 2 < p) (hn : ¬p ∣ N) (z : ℝ) :
    localFactor N p z = 1 + (2*z - z^2) / ((p : ℝ) * (p-2 : ℝ)) := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  rw [localFactor, ite_eq_right (not_or_intro (Nat.ne_of_gt hp) hn)]
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 2 ≠ 0)]
  ring

theorem good_value {N p : ℕ} (hp : 2 < p) (hn : ¬p ∣ N) :
    localFactor N p 1 = ((p : ℝ) - 1)^2 / ((p : ℝ) * (p-2 : ℝ)) := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  rw [good_expansion hp hn]
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 2 ≠ 0)]
  ring

theorem good_z_derivative {N p : ℕ} (hp : 2 < p) (hn : ¬p ∣ N) :
    HasDerivAt (localFactor N p) 0 1 := by
  rw [show localFactor N p =
      (fun z : ℝ => 1 + (2*z-z^2) / ((p : ℝ) * (p-2 : ℝ))) from
    funext (good_expansion hp hn)]
  have h := (((hasDerivAt_id (1 : ℝ)).const_mul 2).sub
    ((hasDerivAt_id (1 : ℝ)).pow 2)).div_const ((p : ℝ) * (p-2 : ℝ))
  simpa using h.const_add 1

private theorem z_derivative {p : ℕ} (hp : 0 < p) :
    HasDerivAt (fun s : ℝ => (p : ℝ) ^ (-s)) (-Real.log p) 0 := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp
  simpa using (hasDerivAt_const (0 : ℝ) (p : ℝ)).rpow ((hasDerivAt_id (0 : ℝ)).neg) h

theorem good_s_derivative {N p : ℕ} (hp : 2 < p) (hn : ¬p ∣ N) :
    HasDerivAt (fun s : ℝ => localFactor N p ((p : ℝ) ^ (-s))) 0 0 := by
  have hd := (good_z_derivative hp hn).comp_of_eq 0 (z_derivative (by omega : 0 < p))
    (by simp only [neg_zero, Real.rpow_zero])
  exact hd.congr_deriv (zero_mul _)

theorem bad_log_derivative {N p : ℕ} (hp : Nat.Prime p) (hn : p = 2 ∨ p ∣ N) :
    HasDerivAt (fun s : ℝ => Real.log (localFactor N p ((p : ℝ) ^ (-s))))
      (Real.log p / ((p : ℝ)-1)) 0 := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hne : 1 - 1 / (p : ℝ) ≠ 0 := by
    have := (div_lt_one hp0).mpr h
    linarith
  have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((z_derivative hp.pos).div_const (p : ℝ))
  rw [show (fun s : ℝ => Real.log (localFactor N p ((p : ℝ) ^ (-s)))) =
      (fun s : ℝ => Real.log (1 - (p : ℝ)^(-s)/p)) by simp [localFactor, hn]]
  apply (hd.log (by simpa using hne)).congr_deriv
  change (0 - -Real.log p / p) / (1 - (p : ℝ)^(-(0 : ℝ))/p) = Real.log p / ((p : ℝ)-1)
  simp only [neg_zero, Real.rpow_zero, neg_div, sub_neg_eq_add, zero_add]
  field_simp [hp0.ne', (by linarith : (p : ℝ) - 1 ≠ 0), hne]

/-- The coefficient majorant at every real radius at least one, uniform in the prime. -/
theorem good_abs_bound {p : ℕ} (hp : 2 < p) {z : ℝ} (hz : 1 ≤ z) :
    (2*z + z^2) / ((p : ℝ) * (p-2 : ℝ)) ≤ 9*z^2/(p : ℝ)^2 := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have pos : (0 : ℝ) < p := by linarith
  apply (div_le_div_iff₀ (mul_pos pos (by linarith)) (sq_pos_of_pos pos)).mpr
  calc
    _ ≤ (3*z^2)*(p : ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_nonneg (by linarith : 0 ≤ z) (sub_nonneg.mpr hz)]
    _ = (3*z^2*(p : ℝ))*p := by ring
    _ ≤ (3*z^2*(p : ℝ))*(3*(p-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem good_abs_rpow_bound {p : ℕ} (hp : 2 < p) {η : ℝ} (hη : 0 ≤ η) :
    (2*(p : ℝ)^η + ((p : ℝ)^η)^2) / ((p : ℝ) * (p-2 : ℝ)) ≤
      9*((p : ℝ)^η)^2/(p : ℝ)^2 :=
  good_abs_bound hp (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ p by omega)) hη)

end LiLiuRemoteEuler

#print axioms LiLiuRemoteEuler.good_expansion
#print axioms LiLiuRemoteEuler.good_value
#print axioms LiLiuRemoteEuler.good_z_derivative
#print axioms LiLiuRemoteEuler.good_s_derivative
#print axioms LiLiuRemoteEuler.bad_log_derivative
#print axioms LiLiuRemoteEuler.good_abs_rpow_bound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace LiLiuRemoteRiesz

/-- A logarithmic displacement and exponential cutoff with exactly prescribed power loss. -/
theorem cutoff_rpow_neg {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (D : ℝ) :
    (Real.exp (2*D*L*Real.log L/c))^(-(c/(2*L))) = L^(-D) := by
  rw [← Real.exp_mul, Real.rpow_def_of_pos hL]
  congr 1
  field_simp

/-- Height bounded by a fixed multiple of log N costs at most one factor of log N. -/
theorem grid_height_log_le {N : ℕ} (hN : 4 ≤ N) {K t : ℝ} (hK : 0 ≤ K)
    (hL : 2 ≤ Real.log N) (ht : |t| ≤ K*Real.log N) :
    Real.log (34*(N:ℝ)*(|t|+2)) + 1 ≤ 50*(K+2)*Real.log N := by
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hNp.ne']
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 34)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < |t| + 2 by positivity)
  nlinarith only [h₁,h₂,ht,hL,mul_nonneg hK (show 0 ≤ Real.log N by linarith)]

/-- Explicit constant for the one-character bound after the cutoff and height are substituted. -/
noncomputable def cutoffConstant (c K : ℝ) : ℝ := (4*7168/Real.pi)*(400*(K+2)/c^3)

theorem single_character_cutoff_bound {N : ℕ} (hN : 4 ≤ N) {c K t : ℝ} (hc : 0 < c)
    (hK : 0 ≤ K) (hL : 2 ≤ Real.log N) (ht : |t| ≤ K*Real.log N) (D : ℝ) :
    let L := Real.log N
    let δ := c/(2*L)
    let X := Real.exp (2*D*L*Real.log L/c)
    (4*7168/Real.pi)*X^(-δ)/δ^3*(Real.log (34*(N:ℝ)*(|t|+2))+1) ≤
      cutoffConstant c K * L^(4-D) := by
  intro L δ X
  have hLp : 0 < L := by dsimp [L]; linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpow : X^(-δ) = L^(-D) := cutoff_rpow_neg hLp hc D
  rw [hpow]
  have hlog := grid_height_log_le hN hK hL ht
  calc
    _ ≤ (4*7168/Real.pi)*L^(-D)/δ^3*(50*(K+2)*L) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = cutoffConstant c K * L^(4-D) := by
      rw [sub_eq_add_neg, Real.rpow_add hLp, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
      dsimp [cutoffConstant, δ]
      field_simp
      ring

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.cutoff_rpow_neg
#print axioms LiLiuRemoteRiesz.grid_height_log_le
#print axioms LiLiuRemoteRiesz.single_character_cutoff_bound

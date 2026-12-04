import RemoteUniformHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

noncomputable section
open Complex Finset

namespace LiLiuRemoteSelberg

theorem boxFactor_norm_le_one (d : ℝ) (n : ℕ) (u : ℝ) :
    ‖boxFactor d n u‖ ≤ 1 := by
  unfold boxFactor
  cases n with
  | zero => simp
  | succ n =>
    rw [norm_div]
    apply (div_le_one (norm_pos_iff.mpr (by exact_mod_cast Nat.succ_ne_zero n))).mpr
    apply (norm_sum_le ..).trans_eq
    rw [Complex.norm_natCast]
    simp [Complex.norm_exp]

theorem boxFactor_norm_le_gap {d u : ℝ} {n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hu : 0 < |u|) (hu' : |u| * d ≤ 1) :
    ‖boxFactor d n u‖ ≤ 4 / ((n:ℝ) * |u| * d) := by
  unfold boxFactor
  let z := Complex.exp (I * ((u*d : ℝ) : ℂ))
  have hpow (k : ℕ) : Complex.exp (I * ((u*((k:ℝ)*d) : ℝ) : ℂ)) = z^k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnorm : ‖z‖ = 1 := by simp [z,Complex.norm_exp]
  have ha : |u*d/2| = |u| * d/2 := by rw [abs_div,abs_mul,abs_of_pos hd]; norm_num
  have hhalf : |u*d/2| ≤ Real.pi/2 := by rw [ha]; linarith only [hu',Real.two_le_pi]
  have hsin := Real.mul_abs_le_abs_sin hhalf
  rw [ha] at hsin
  have hpi : (1:ℝ)/2 ≤ 2/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith only [Real.pi_lt_four]
  have hlower : |u| * d/2 ≤ ‖z-1‖ := by
    dsimp only [z]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hsin,mul_le_mul_of_nonneg_right hpi (show 0 ≤ |u| * d/2 by positivity)]
  have hgeom := congrArg norm (geom_sum_mul z n)
  rw [norm_mul] at hgeom
  have hbound : ‖∑ k ∈ range n, z^k‖ * (|u| * d/2) ≤ 2 := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (norm_nonneg _)
    _ = _ := hgeom
    _ ≤ 2 := (norm_sub_le (z^n) 1).trans_eq (by simp [norm_pow,hnorm]; norm_num)
  simp only [hpow,norm_div,Complex.norm_natCast]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ hn' (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hbound hn'.le
  linarith only [hh]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.boxFactor_norm_le_one
#print axioms LiLiuRemoteSelberg.boxFactor_norm_le_gap

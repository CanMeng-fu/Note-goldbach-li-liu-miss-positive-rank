import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

noncomputable section
open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

private theorem binomial_factor_norm (x : ℝ) :
    ‖(1 + Complex.exp (Complex.I * ((2*x : ℝ) : ℂ))) / 2‖ = |Real.cos x| := by
  have hc := Complex.two_cos (x : ℂ)
  have he : (1 + Complex.exp (Complex.I * ((2*x : ℝ) : ℂ))) / 2 =
      (Real.cos x : ℂ) * Complex.exp ((x : ℂ)*Complex.I) := by
    apply (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
    rw [Complex.ofReal_cos, show Complex.cos (x:ℂ)*Complex.exp ((x:ℂ)*Complex.I)*2 =
      (2*Complex.cos (x:ℂ))*Complex.exp ((x:ℂ)*Complex.I) by ring, hc, add_mul,
      ←Complex.exp_add,←Complex.exp_add]
    push_cast
    rw [show -(x:ℂ)*Complex.I + (x:ℂ)*Complex.I = 0 by ring,Complex.exp_zero,add_comm]
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- A binomial average uses uniformly bounded heights while damping every
frequency in a fixed positive conductor band exponentially in log N. -/
theorem eventually_binomial_height_scale {h B E : ℝ} (hh : 0 < h) (hB : 0 < B) (hE : 0 < E) :
    ∃ M K : ℝ, 0 < M ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log N
      let m := ⌈M*L⌉₊
      let d := 2/(B*L)
      (m:ℝ)*d ≤ K ∧ ∀ u : ℝ, h*L ≤ u → u ≤ B*L →
        ‖(1+Complex.exp (Complex.I * ((u*d : ℝ) : ℂ)))/2‖^m ≤ Real.exp (-E*L) := by
  let y := min 1 (h/B)
  have hy : 0 < y := lt_min zero_lt_one (div_pos hh hB)
  have hy1 : y ≤ 1 := min_le_left ..
  have hpi : (2:ℝ) < Real.pi := by linarith only [Real.pi_gt_three]
  have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hc1 : Real.cos y < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ (0:ℝ) by norm_num)
      (by linarith : y ≤ Real.pi) hy
  let c := -Real.log (Real.cos y)
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hcos hc1)
  let M := E/c
  have hM : 0 < M := div_pos hE hc
  let K := 2*(M+1)/B
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨M,K,hM,hK,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop 1] with N hL
  intro L m d
  change 1 ≤ L at hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hBL : 0 < B*L := mul_pos hB hLp
  have hm : M*L ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) ≤ (M+1)*L := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hM.le hLp.le)
    change (m:ℝ) < M*L+1 at hceil
    linarith only [hceil,hL]
  constructor
  · change (m:ℝ)*(2/(B*L)) ≤ 2*(M+1)/B
    rw [←mul_div_assoc, div_le_div_iff₀ hBL hB]
    linarith only [mul_le_mul_of_nonneg_right hm' hB.le]
  · intro u hlo hhi
    let x := u/(B*L)
    have hxy : y ≤ x := by
      apply (min_le_right 1 (h/B)).trans
      apply (le_div_iff₀ hBL).mpr
      simpa only [←mul_assoc,div_mul_cancel₀ _ hB.ne'] using hlo
    have hx : x ≤ 1 := (div_le_one hBL).mpr hhi
    have hcosx := Real.cos_nonneg_of_mem_Icc (x:=x) ⟨by linarith,by linarith⟩
    have hfactor : ‖(1+Complex.exp (Complex.I * ((u*d : ℝ) : ℂ)))/2‖ ≤ Real.cos y := by
      rw [show u*d = 2*x by dsimp only [d,x]; ring,binomial_factor_norm,abs_of_nonneg hcosx]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hy.le (by linarith) hxy
    apply (pow_le_pow_left₀ (norm_nonneg _) hfactor m).trans
    rw [← Real.exp_log hcos]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hmul : M*c=E := div_mul_cancel₀ _ hc.ne'
    have h := mul_le_mul_of_nonneg_right hm hc.le
    rw [show M*L*c = (M*c)*L by ring,hmul] at h
    dsimp only [c] at h
    linarith only [h]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_binomial_height_scale

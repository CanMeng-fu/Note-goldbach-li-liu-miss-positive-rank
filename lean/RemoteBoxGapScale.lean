import RemoteBoxFactorBound
import RemoteUniformHeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Filter

namespace LiLiuRemoteSelberg

/-- A convolution of finite uniform grids suppresses all fixed nonzero gaps
outside a prescribed interval, using only heights of order log N. -/
theorem eventually_box_gap_scale {B γ E : ℝ} (hB : 0<B) (hγ : 0<γ) (hE : 0<E) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ u : ℝ, γ≤(abs u) → (abs u)≤B*L →
          ‖boxFactor d n u‖^m ≤ Real.exp (-E*L) := by
  let C := E/Real.log 2
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0<C := div_pos hE hlog
  let K := (C+1)*(8/γ+1)
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (1/B)] with N h1 hB'
  intro L
  change 1≤L at h1
  change 1/B≤L at hB'
  have hBL : 1≤B*L := by simpa only [mul_comm] using (div_le_iff₀ hB).mp hB'
  let d := 1/(B*L)
  have hd : 0<d := one_div_pos.mpr (zero_lt_one.trans_le hBL)
  have hd1 : d≤1 := (div_le_iff₀ (zero_lt_one.trans_le hBL)).mpr (by simpa using hBL)
  let n := ⌈8/(γ*d)⌉₊
  let m := ⌈C*L⌉₊
  have hγd : 0<γ*d := mul_pos hγ hd
  have hn₀ : 8/(γ*d)≤(n:ℝ) := Nat.le_ceil _
  have hn : 0<n := Nat.cast_pos.mp ((div_pos (by norm_num) hγd).trans_le hn₀)
  have hn' := Nat.ceil_lt_add_one (div_nonneg (show 0≤(8:ℝ) by norm_num) hγd.le)
  change (n:ℝ)<8/(γ*d)+1 at hn'
  have hnd : (n:ℝ)*d ≤ 8/γ+1 := calc
    _ ≤ (8/(γ*d)+1)*d := mul_le_mul_of_nonneg_right hn'.le hd.le
    _ = 8/γ+d := by field_simp
    _ ≤ _ := by linarith only [hd1]
  have hL := zero_lt_one.trans_le h1
  have hm := Nat.ceil_lt_add_one (mul_nonneg hC.le hL.le)
  change (m:ℝ)<C*L+1 at hm
  have hm' : (m:ℝ)≤(C+1)*L := by linarith only [hm,h1]
  refine ⟨d,n,m,hd,hn,?_,?_⟩
  · calc
      _ = (m:ℝ)*((n:ℝ)*d) := by ring
      _ ≤ ((C+1)*L)*(8/γ+1) := mul_le_mul hm' hnd (by positivity) (by positivity)
      _ = K*L := by dsimp only [K]; ring
  · intro u hu hgap
    have hu' := hγ.trans_le hu
    have hscale : (abs u)*d≤1 := by
      change (abs u)*(1/(B*L))≤1
      rw [mul_one_div,div_le_one (zero_lt_one.trans_le hBL)]
      exact hgap
    have hlow : 8≤(n:ℝ)*(abs u)*d := calc
      8 ≤ (n:ℝ)*(γ*d) := (div_le_iff₀ hγd).mp hn₀
      _ ≤ (n:ℝ)*((abs u)*d) := by gcongr
      _ = _ := by ring
    have hh : ‖boxFactor d n u‖≤1/2 := (boxFactor_norm_le_gap hd hn hu' hscale).trans
      ((div_le_iff₀ (show 0<(n:ℝ)*(abs u)*d by positivity)).mpr (by linarith only [hlow]))
    apply (pow_le_pow_left₀ (norm_nonneg _) hh m).trans
    have hhalf : (1/2:ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
    rw [hhalf,←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right (Nat.le_ceil (C*L)) hlog.le
    have hcoef : C*Real.log 2=E := div_mul_cancel₀ _ hlog.ne'
    change C*L*Real.log 2 ≤ (m:ℝ)*Real.log 2 at ht
    calc
      _ ≤ -(C*L*Real.log 2) := by linarith only [ht]
      _ = -E*L := by rw [←hcoef]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_box_gap_scale

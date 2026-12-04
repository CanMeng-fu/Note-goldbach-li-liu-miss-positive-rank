import RemoteNegativeZetaCut
import RemoteSelbergGridEntries
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open ConditionalGoldbach Complex Finset Filter
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem positive_power_sum {Y : ℕ} (hY : 0 < Y) {β : ℝ} (hβ : 0 ≤ β)
    (he : Real.log Y * β ≤ 1) :
    ∑ n ∈ Icc 1 Y, (n:ℝ)^(-1+β) ≤ Real.exp 1*(1+Real.log Y) := by
  have hYp : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hYe : (Y:ℝ)^β ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hYp, Real.exp_le_exp]
    exact he
  calc
    _ ≤ ∑ n ∈ Icc 1 Y, Real.exp 1*(n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨ha,hb⟩ := mem_Icc.mp hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast ha
      rw [Real.rpow_add hn', Real.rpow_neg_one, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow hn'.le (by exact_mod_cast hb) hβ).trans hYe) (by positivity)
    _ = Real.exp 1 * ∑ n ∈ Icc 1 Y, (n:ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log Y) (Real.exp_pos _).le

private theorem grid_cut_error {c L : ℝ} (hc : 0 < c) (hL : 2 ≤ L) (hcL : 8*c ≤ L)
    {Y : ℕ} (hY : 2 ≤ Y) (hpow : L^8 ≤ (Y:ℝ))
    {r : ℕ} (hr : (r:ℝ) ≤ 2*L^2) (i j : Fin r) :
    let w := gridPoint c L i + conj (gridPoint c L j)
    (r:ℝ)*‖-riemannZeta (1-w)-negativeZetaCut Y w‖ ≤ (8/3)*(2+8*Real.pi*c) := by
  intro w
  have hp : 0 < L := by linarith
  have hw : w.re = 2*c/L := by simp [w,gridPoint,line]; ring
  have hw0 : 0 < w.re := hw ▸ (by positivity)
  have hw1 : w.re ≤ 1/4 := by rw [hw,div_le_iff₀ hp]; linarith
  have hwim : w.im = gridHeight c L i - gridHeight c L j := by simp [w,gridPoint,line,sub_eq_add_neg]
  have hi := gridHeight_le hc hp hr i
  have hj := gridHeight_le hc hp hr j
  have hnorm : 1 + ‖w‖ ≤ (2+8*Real.pi*c)*L := by
    have hb := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw0,hwim] at hb
    nlinarith only [hb, abs_sub (gridHeight c L i) (gridHeight c L j), hi, hj, hL, hw1]
  have hY1 : (1:ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hdec : (Y:ℝ)^(-1+w.re) ≤ (L^4)⁻¹ := calc
    _ ≤ (Y:ℝ)^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    _ ≤ (L^8)^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_nonpos (by positivity) hpow (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast_mul hp.le 8, show ((8:ℕ):ℝ)* -(1/2:ℝ) = -(4:ℝ) by norm_num,
        Real.rpow_neg hp.le]
      norm_cast
  have he := negativeZetaCut_error (Y:=Y) (by omega) hw0 hw1
  have hC : 0 ≤ 2+8*Real.pi*c := by positivity
  calc
    _ ≤ (2*L^2) * ((4/3)*(1+‖w‖)*(Y:ℝ)^(-1+w.re)) :=
      mul_le_mul hr he (norm_nonneg _) (by positivity)
    _ ≤ (2*L^2)*((4/3)*((2+8*Real.pi*c)*L)*(L^4)⁻¹) := by gcongr
    _ = ((8/3)*(2+8*Real.pi*c))/L := by field_simp; ring
    _ ≤ _ := (div_le_self (by positivity) (by linarith))

/-- One common truncation bounds both the scalar Dirichlet mass and the
row-summed Euler--Maclaurin remainder for every admissible grid. -/
theorem eventually_model_cut_scale {c α ε : ℝ} (hc : 0 < c) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      ∃ Y : ℕ, 2 ≤ Y ∧ (∑ n ∈ Icc 1 Y, (n:ℝ)^(-1+2*c/L)) ≤ α*L ∧
        ∀ r : ℕ, (r:ℝ) ≤ 2*L^2 → ∀ i j : Fin r,
          let w := gridPoint c L i + conj (gridPoint c L j)
          (r:ℝ)*‖-riemannZeta (1-w)-negativeZetaCut Y w‖ ≤ ε*L := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hrat : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hconst : Tendsto (fun x : ℝ => (1+Real.log 2)/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hratio : Tendsto (fun x : ℝ => (1+Real.log 2+8*Real.log x)/x) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using hconst.add (hrat.const_mul 8)
  have hβ := ((hratio.comp hlog).eventually_le_const (by positivity : (0:ℝ) < 1/(2*c)))
  have hα' := ((hratio.comp hlog).eventually_le_const (by positivity : (0:ℝ) < α/Real.exp 1))
  filter_upwards [hβ,hα',hlog.eventually_ge_atTop 2, hlog.eventually_ge_atTop (8*c),
    hlog.eventually_ge_atTop ((8/3)*(2+8*Real.pi*c)/ε)] with N hb ha hL hcL he
  let L := Real.log (N:ℝ)
  let Y := ⌈L^8⌉₊
  change 2 ≤ L at hL
  change (8/3)*(2+8*Real.pi*c)/ε ≤ L at he
  have hp : 0 < L := by linarith
  have hpow : L^8 ≤ (Y:ℝ) := Nat.le_ceil _
  have hpow2 : 2 ≤ L^8 := by
    calc (2:ℝ) ≤ 2^8 := by norm_num
         _ ≤ L^8 := by gcongr
  have hY : 2 ≤ Y := by exact_mod_cast hpow2.trans hpow
  have hYp : 0 < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hceil : (Y:ℝ) < L^8+1 := Nat.ceil_lt_add_one (by positivity)
  have hYlog : Real.log (Y:ℝ) ≤ Real.log 2+8*Real.log L := by
    have q := Real.log_le_log hYp (by linarith only [hceil,hpow2] : (Y:ℝ) ≤ 2*L^8)
    simpa [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero 8 hp.ne'), Real.log_pow] using q
  change (1+Real.log 2+8*Real.log L)/L ≤ 1/(2*c) at hb
  change (1+Real.log 2+8*Real.log L)/L ≤ α/Real.exp 1 at ha
  have hβY : Real.log (Y:ℝ)*(2*c/L) ≤ 1 := by
    have ht := (div_le_div_iff₀ hp (by positivity : 0 < 2*c)).mp hb
    rw [← mul_div_assoc,div_le_iff₀ hp]
    nlinarith only [ht,mul_le_mul_of_nonneg_right hYlog (by positivity : 0 ≤ 2*c),hc]
  refine ⟨Y,hY,(positive_power_sum (by omega) (by positivity) hβY).trans ?_,?_⟩
  · have ht := (div_le_div_iff₀ hp (Real.exp_pos 1)).mp ha
    nlinarith only [ht,mul_le_mul_of_nonneg_left hYlog (Real.exp_pos 1).le]
  · intro r hr i j
    exact (grid_cut_error hc hL hcL hY hpow hr i j).trans (by
      change _ ≤ ε*L
      rw [mul_comm ε]
      exact (div_le_iff₀ hε).mp he)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_model_cut_scale

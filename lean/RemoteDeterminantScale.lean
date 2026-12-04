import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

private theorem determinant_envelope {D E : ℝ} {N A T r : ℕ} (hD : 1 ≤ D)
    (hL1 : 1 ≤ Real.log N) (hAN : A ≤ N) (hE : 1 ≤ E) (hT : (T:ℝ) ≤ E)
    (hr : (r:ℝ) ≤ 2*(Real.log N)^2) :
    let L := Real.log N
    let X := Real.exp (D*L)
    let M := ⌊X⌋₊
    2*(2*(T:ℝ)+1)*(2*((r:ℝ)*((D+3)*L))^4/(N:ℝ))*
      (1+Real.log A)^2*(1+Real.log (M+1:ℕ)) ≤
      (768*(D+3)^4*(D+2))*(L^15*(E/(N:ℝ))) := by
  intro L X M
  change 1 ≤ L at hL1
  change (r:ℝ) ≤ 2*L^2 at hr
  have hL := zero_lt_one.trans_le hL1
  have hX : 1 ≤ X := Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hL.le)
  have hA : 1+Real.log A ≤ 2*L := by
    by_cases hAz : A = 0
    · simp only [hAz,Nat.cast_zero,Real.log_zero,add_zero]; linarith
    · have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAz)) (Nat.cast_le.mpr hAN : (A:ℝ) ≤ N)
      change Real.log A ≤ L at h
      linarith only [h,hL1]
  have hM : (M:ℝ) ≤ X := Nat.floor_le (Real.exp_pos _).le
  have hMX : ((M+1:ℕ):ℝ) ≤ 2*X := by push_cast; linarith only [hM,hX]
  have hlogM := Real.log_le_log (by positivity) hMX
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos _).ne',Real.log_exp] at hlogM
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  have hM' : 1+Real.log (M+1:ℕ) ≤ (D+2)*L := by linarith only [hlogM,htwo,hL1]
  have hT' : 2*(T:ℝ)+1 ≤ 3*E := by linarith only [hE,hT]
  calc
    _ ≤ 2*(3*E)*(2*((2*L^2)*((D+3)*L))^4/(N:ℝ))*(2*L)^2*((D+2)*L) := by
      have hnon : 0 ≤ 1+Real.log A := by linarith only [Real.log_natCast_nonneg A]
      have hnM : 0 ≤ 1+Real.log (M+1:ℕ) := by linarith only [Real.log_natCast_nonneg (M+1)]
      have hpos : 0 ≤ (D+3)*L := mul_nonneg (by linarith) hL.le
      gcongr
    _ = _ := by ring

theorem eventually_small_determinant_scale {D θ a : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ)
    (hθ' : θ < 1) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      ∀ A : ℕ, A ≤ N → ∀ T : ℕ, (T:ℝ) ≤ Real.exp (θ*L) → ∀ r : ℕ, (r:ℝ) ≤ 2*L^2 →
        2*(2*(T:ℝ)+1)*(2*((r:ℝ)*((D+3)*L))^4/(N:ℝ))*
          (1+Real.log A)^2*(1+Real.log (M+1:ℕ)) ≤ a := by
  let C := 768*(D+3)^4*(D+2)
  have hC : 0 < C := by dsimp only [C]; positivity [zero_lt_one.trans_le hD]
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdecay : Tendsto (fun y : ℝ => y^15 * Real.exp (-(1-θ)*y)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (15 : ℕ) (1-θ) (sub_pos.mpr hθ')
  filter_upwards [hlog.eventually_ge_atTop 1,
    (hdecay.comp hlog).eventually_le_const (div_pos ha hC),eventually_ge_atTop (1:ℕ)]
    with N hL1 hsmall hN
  intro L X M A hAN T hT r hr
  change 1 ≤ L at hL1
  change L^15*Real.exp (-(1-θ)*L) ≤ a/C at hsmall
  have hL := zero_lt_one.trans_le hL1
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hE : 1 ≤ Real.exp (θ*L) := Real.one_le_exp_iff.mpr (mul_nonneg hθ hL.le)
  have hratio : Real.exp (θ*L)/(N:ℝ) = Real.exp (-(1-θ)*L) := by
    conv_lhs => rhs; rw [← Real.exp_log hNr]
    rw [← Real.exp_sub]
    congr 1
    dsimp only [L]
    ring
  apply (determinant_envelope hD hL1 hAN hE hT hr).trans
  change C*(L^15*(Real.exp (θ*L)/(N:ℝ))) ≤ a
  rw [hratio, mul_comm]
  exact (le_div_iff₀ hC).mp hsmall

theorem eventually_log_determinant_scale {D a : ℝ} (hD : 1 ≤ D) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      ∀ A : ℕ, A ≤ N → ∀ T : ℕ, (T:ℝ) ≤ (N:ℝ)/L^16 → ∀ r : ℕ, (r:ℝ) ≤ 2*L^2 →
        2*(2*(T:ℝ)+1)*(2*((r:ℝ)*((D+3)*L))^4/(N:ℝ))*
          (1+Real.log A)^2*(1+Real.log (M+1:ℕ)) ≤ a := by
  let C := 768*(D+3)^4*(D+2)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdecay : Tendsto (fun y : ℝ => y^16 * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 16
  filter_upwards [hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (C/a),
    (hdecay.comp hlog).eventually_le_const zero_lt_one,eventually_ge_atTop (1:ℕ)]
    with N hL1 hCa hpow hN
  intro L X M A hA T hT r hr
  change 1 ≤ L at hL1
  change C/a ≤ L at hCa
  change L^16 * Real.exp (-L) ≤ 1 at hpow
  have hL := zero_lt_one.trans_le hL1
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hexp : Real.exp L = (N:ℝ) := Real.exp_log hNr
  rw [Real.exp_neg,hexp,←div_eq_mul_inv,div_le_one hNr] at hpow
  have hE : 1 ≤ (N:ℝ)/L^16 := (one_le_div (by positivity)).mpr hpow
  apply (determinant_envelope hD hL1 hA hE hT hr).trans
  change C*(L^15*((N:ℝ)/L^16/(N:ℝ))) ≤ a
  calc
    _ = C/L := by field_simp
    _ ≤ a := (div_le_iff₀ hL).mpr (by linarith only [(div_le_iff₀ ha).mp hCa])

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_small_determinant_scale
#print axioms LiLiuRemoteSelberg.eventually_log_determinant_scale

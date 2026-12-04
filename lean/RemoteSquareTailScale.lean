import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

noncomputable section
open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

/-- A single square cutoff controls all upper endpoints whose logarithm
is bounded by a fixed multiple of the conductor logarithm. -/
theorem eventually_square_tail_scale {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Y := ⌊Real.sqrt (N:ℝ)/2⌋₊
      1 ≤ Y ∧ 2*Y^2<N ∧ ∀ X : ℕ, 1 ≤ X → Real.log X ≤ D*L →
        2*((4:ℝ)^16*(N:ℝ)^(1/4:ℝ)*Real.log X*
            (1/(Y:ℝ)+(1+Real.log X)/(N:ℝ)))*(Real.log X*(1+Real.log X)) ≤ 1 := by
  let C := (4:ℝ)^16
  let B := 24*C*D^4
  have hD0 : 0 < D := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow := ((isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<1/4)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (one_div_pos.mpr hB)
  filter_upwards [eventually_ge_atTop (16:ℕ),hlog.eventually_ge_atTop 1,hpow] with N hN hL hp
  let L := Real.log (N:ℝ)
  let q := Real.sqrt (N:ℝ)
  let p := (N:ℝ)^(1/4:ℝ)
  let Y := ⌊q/2⌋₊
  change 1 ≤ L at hL
  change ‖L^(4:ℝ)‖ ≤ 1/B*‖p‖ at hp
  have hn : 16 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have hq : 4 ≤ q := (Real.le_sqrt (by norm_num) hn0.le).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := Real.rpow_pos_of_pos hn0 _
  have hq2 : q^2 = N := Real.sq_sqrt hn0.le
  have hp2 : p^2 = q := by
    dsimp only [p,q]
    rw [← Real.rpow_mul_natCast hn0.le,Real.sqrt_eq_rpow]
    norm_num
  have hqN : q ≤ N := Real.sqrt_le_self_iff.mpr (.inr (by linarith))
  have hYl : q/4 ≤ (Y:ℝ) := by have hf := Nat.lt_floor_add_one (q/2); dsimp [Y]; linarith
  have hYu : (Y:ℝ) ≤ q/2 := Nat.floor_le (by positivity)
  have hY1 : (1:ℝ) ≤ Y := by linarith
  have hY0 : 0 < (Y:ℝ) := by linarith
  have hYsq : (2:ℝ)*(Y:ℝ)^2 < N := by
    have h := pow_le_pow_left₀ hY0.le hYu 2
    nlinarith only [h,hq2,hn0]
  rw [show L^(4:ℝ) = L^4 by norm_cast, Real.norm_of_nonneg (by positivity : 0 ≤ L^4),
    Real.norm_of_nonneg hp0.le] at hp
  have hlim : B*L^4 ≤ p := by
    rw [one_div_mul_eq_div] at hp
    linarith only [(le_div_iff₀ hB).mp hp]
  refine ⟨by exact_mod_cast hY1, by exact_mod_cast hYsq, ?_⟩
  intro X _ hX
  let x := Real.log (X:ℝ)
  change x ≤ D*L at hX
  change 2*(C*p*x*(1/(Y:ℝ)+(1+x)/(N:ℝ)))*(x*(1+x)) ≤ 1
  have hx0 : 0 ≤ x := Real.log_natCast_nonneg _
  have hDL : 1 ≤ D*L := one_le_mul_of_one_le_of_one_le hD hL
  have hx1 : 1+x ≤ 2*(D*L) := by linarith
  have hfrac : 1/(Y:ℝ)+(1+x)/(N:ℝ) ≤ 6*(D*L)/q := by
    have hl : 1/(Y:ℝ) ≤ 4/q := (div_le_div_iff₀ hY0 hq0).mpr (by linarith)
    have hr := div_le_div_of_nonneg_left (by linarith : 0 ≤ 1+x) hq0 hqN
    have hu := div_le_div_of_nonneg_right hx1 hq0.le
    have h' := add_le_add hl (hr.trans hu)
    apply h'.trans
    rw [← add_div,div_le_div_iff_of_pos_right hq0]
    linarith
  calc
    _ ≤ 2*(C*p*(D*L)*(6*(D*L)/q))*((D*L)*(2*(D*L))) := by gcongr
    _ = (B*L^4)/p := by
      rw [←hp2]
      dsimp only [B]
      field_simp
      ring
    _ ≤ 1 := (div_le_one hp0).mpr hlim

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_square_tail_scale

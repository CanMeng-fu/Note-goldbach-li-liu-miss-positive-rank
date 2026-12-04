import RemoteSmoothPrimeRow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Finset ConditionalGoldbach Filter
open scoped Topology

namespace LiLiuRemoteSelberg

theorem smoothPrimeRow_norm_le {r : ℕ} {X σ B : ℝ} {n : ℕ}
    (hX : 1 < X) (hσ : 0 ≤ σ) (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
    (hb : Real.log n ≤ B) :
    ‖smoothPrimeRow X σ t z n‖ ≤ (r : ℝ)*‖z‖*B/Real.sqrt n := by
  have hl := Real.log_natCast_nonneg n
  have hw := smoothedPerronWeight_nonneg_le_one hX n
  have he : Real.exp (-σ*Real.log n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) hl)
  have hpow : 0 ≤ Real.log n/Real.sqrt n := div_nonneg hl (Real.sqrt_nonneg _)
  have ha := mul_nonneg hpow hw.1
  have hamp : Real.log n/Real.sqrt n * smoothedPerronWeight X n * Real.exp (-σ*Real.log n)
      ≤ B/Real.sqrt n :=
    (mul_le_of_le_one_right ha he).trans ((mul_le_of_le_one_right hpow hw.2).trans
      (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)))
  let v (j : Fin r) := Complex.exp (Complex.I * ((-t j * Real.log n : ℝ) : ℂ))
  have hv (j : Fin r) : ‖v j‖ = 1 := by
    dsimp only [v]
    rw [mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I]
  have hsum : ‖∑ j, z j*v j‖ ≤ (r : ℝ)*‖z‖ := calc
    _ ≤ ∑ j, ‖z j*v j‖ := norm_sum_le ..
    _ ≤ ∑ _j : Fin r, ‖z‖ := sum_le_sum fun j _ => by
      rw [norm_mul,hv,mul_one]
      exact PiLp.norm_apply_le z j
    _ = _ := by simp
  rw [smoothPrimeRow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ha (Real.exp_pos _).le)]
  apply (mul_le_mul hamp hsum (norm_nonneg _) (div_nonneg (hl.trans hb) (Real.sqrt_nonneg _))).trans_eq
  ring

theorem eventually_shift_variation_scale {D h a : ℝ} (hD : 1 ≤ D) (hh : 0 < h) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ r : ℕ, (r : ℝ) ≤ 2*L^2 →
        4*((r : ℝ)^2*((D+3)*L)^2/Real.sqrt N)*Real.sqrt A ≤ a := by
  let C := 16*(D+3)^2
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun x : ℝ => x^6 * Real.exp (-(h/2)*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℕ) (h/2) (half_pos hh)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(ht.comp hl).eventually_le_const (div_pos ha hC),eventually_ge_atTop (1 : ℕ)]
    with N hsmall hn
  intro L A r hr
  change L^6 * Real.exp (-(h/2)*L) ≤ a/C at hsmall
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hratio : Real.sqrt A / Real.sqrt N ≤ Real.exp (-(h/2)*L) := by
    apply (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Nat.floor_le (Real.exp_pos ((1-h)*L)).le))
      (Real.sqrt_nonneg (N : ℝ))).trans_eq
    have hs : Real.sqrt N = Real.exp (L/2) := by rw [Real.exp_half,Real.exp_log hp]
    rw [←Real.exp_half,hs,←Real.exp_sub]
    congr 1
    ring
  calc
    _ = 4*(r : ℝ)^2*((D+3)*L)^2*(Real.sqrt A / Real.sqrt N) := by ring
    _ ≤ 4*(2*L^2)^2*((D+3)*L)^2*Real.exp (-(h/2)*L) := by
      gcongr
    _ = (L^6*Real.exp (-(h/2)*L))*C := by dsimp only [C]; ring
    _ ≤ a := (le_div_iff₀ hC).mp hsmall

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.smoothPrimeRow_norm_le
#print axioms LiLiuRemoteSelberg.eventually_shift_variation_scale

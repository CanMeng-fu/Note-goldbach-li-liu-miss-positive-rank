import RemoteFactorMellin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Finset MeasureTheory Complex
open scoped Topology
namespace LiLiuRemoteSelberg

theorem perron_vertical_mass {c H : ℝ} (hc : 0<c) (hH : 0≤H) :
    (∫ t in (-H)..H,(c+|t|)⁻¹)=2*Real.log ((c+H)/c) := by
  let g (t : ℝ) := (c+|t|)⁻¹
  have hg : Continuous g := (continuous_const.add continuous_abs).inv₀ (fun t => (add_pos_of_pos_of_nonneg hc (abs_nonneg t)).ne')
  have hi : (∫ t in (0:ℝ)..H,g t)=Real.log ((c+H)/c) := by
    calc
      _ = ∫ t in (0:ℝ)..H,(c+t)⁻¹ := intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hH] at ht; simp [g,abs_of_nonneg ht.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => t⁻¹),add_zero,integral_inv_of_pos hc (by positivity)]
  have hj := intervalIntegral.integral_comp_neg (a:=0) (b:=H) g
  simp only [g,abs_neg,neg_zero] at hj
  change (∫ t in (0:ℝ)..H,g t)=∫ t in (-H)..0,g t at hj
  change (∫ t in (-H)..H,g t)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-H) 0) (hg.intervalIntegrable 0 H),←hj,hi]; ring

theorem factor_contour_sup_bound (P : Finset (ℕ×ℕ)) (F : ℕ×ℕ→ℂ) {x c H B : ℝ}
    (hx : 0<x) (hc : 0<c) (hH : 0≤H) (hB : 0≤B)
    (hs : ∀ t : ℝ, |t|≤H → ‖factorDirichletSum P F ((c:ℂ)+(t:ℂ)*I)‖≤B) :
    ‖factorContour P F x c H‖≤(1/(2*Real.pi))*(2*x^c*B)*(2*Real.log ((c+H)/c)) := by
  let s (t : ℝ) := (c:ℂ)+(t:ℂ)*I
  let A := 2*x^c*B
  have hA : 0≤A := by dsimp [A]; positivity
  have hi : Continuous (fun t : ℝ => A*(c+|t|)⁻¹) :=
    continuous_const.mul ((continuous_const.add continuous_abs).inv₀ (fun t => (add_pos_of_pos_of_nonneg hc (abs_nonneg t)).ne'))
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=fun t => (x:ℂ)^(s t)/s t*factorDirichletSum P F (s t))
    (g:=fun t => A*(c+|t|)⁻¹) (by linarith : -H≤H) (Filter.Eventually.of_forall (fun t ht => by
      have hre : (s t).re=c := by simp [s]
      have him : (s t).im=t := by simp [s]
      have hs0 : 0<‖s t‖ := lt_of_lt_of_le hc (hre ▸ Complex.re_le_norm (s t))
      have hu := Complex.abs_im_le_norm (s t)
      have hd : 1/‖s t‖≤2/(c+|t|) := (div_le_div_iff₀ hs0 (add_pos_of_pos_of_nonneg hc (abs_nonneg t))).mpr (by
        rw [him] at hu; have hr := Complex.re_le_norm (s t); rw [hre] at hr; linarith)
      rw [norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx,hre,div_eq_mul_one_div]
      apply (mul_le_mul (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hx.le c))
        (hs t (abs_le.mpr ⟨ht.1.le,ht.2⟩)) (norm_nonneg _) (by positivity)).trans_eq
      dsimp only [A]; ring)) (hi.intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul,perron_vertical_mass hc hH] at hb
  rw [factorContour,norm_mul,norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  simpa only [mul_assoc,A] using mul_le_mul_of_nonneg_left hb (by positivity : 0≤1/(2*Real.pi))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.perron_vertical_mass
#print axioms LiLiuRemoteSelberg.factor_contour_sup_bound

import AnalyticNumberTheory.DirichletSeries.Perron
import RemoteFactorRectangles

noncomputable section
open Finset Complex AnalyticNumberTheory.DirichletSeries

namespace LiLiuRemoteSelberg

/-- At a half-integer cutoff a single Perron integral approximates the
product test uniformly, including both neighbouring integer products. -/
theorem half_integer_product_kernel {m n : ℕ} (hn : 0<n) {K c H : ℝ} (hc : 0<c) (hH : 0<H)
    (hxK : (m:ℝ)+1/2≤K) (hnK : (n:ℝ)≤K) :
    let x := (m:ℝ)+1/2
    ‖perronKernel (x/n) c H-(if n ≤ m then (1:ℂ) else 0)‖ ≤ (2*K*x^c)/(Real.pi*H) := by
  intro x
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hx : 0<x := by dsimp [x]; positivity
  have hy : 0<x/n := div_pos hx hn'
  have hK : 0<K := hx.trans_le hxK
  have hden := mul_pos Real.pi_pos hH
  have hpow := Real.rpow_le_rpow hy.le (div_le_self hx.le hn1) hc.le
  have lower {a b : ℝ} (ha : 0<a) (hb : 0<b) (hbk : b≤K) (hgap : 1/2≤b-a) :
      1/(2*K)≤Real.log (b/a) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [show a/b=(b/a)⁻¹ by rw [inv_div],Real.log_inv,inv_div] at hlog
    have hgap' : 1/(2*b)≤1-a/b := by
      field_simp [hb.ne']; linarith only [hgap]
    apply (one_div_le_one_div_of_le (by positivity : 0<2*b) (by gcongr : 2*b≤2*K)).trans
    exact hgap'.trans (by linarith only [hlog])
  have price {l : ℝ} (hl : 1/(2*K)≤l) :
      (x/n)^c/(Real.pi*H*l)≤2*K*x^c/(Real.pi*H) := by
    have hlp := (one_div_pos.mpr (show 0<2*K by positivity)).trans_le hl
    have h1 := (div_le_iff₀ (show 0<2*K by positivity)).mp hl
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le c)
    apply (div_le_div_iff₀ (mul_pos hden hlp) hden).mpr
    apply (mul_le_mul_of_nonneg_right hpow hden.le).trans
    nlinarith only [mul_le_mul_of_nonneg_right h2 hden.le]
  by_cases h : n ≤ m
  · have hg : 1/2≤x-n := by
      have hh : (n:ℝ) ≤ m := by exact_mod_cast h
      dsimp only [x]; linarith only [hh]
    have hu : 1<x/n := (one_lt_div hn').mpr (by linarith only [hg])
    simp only [ite_eq_left h]
    exact (norm_perronKernel_gt_one_sub_one_le hu hc hH).trans (price (lower hn' hx hxK hg))
  · have hnM : (m:ℝ)+1≤n := by exact_mod_cast (show m+1≤n by omega)
    have hg : 1/2≤(n:ℝ)-x := by dsimp [x]; linarith only [hnM]
    have hu : x/n<1 := (div_lt_one hn').mpr (by linarith only [hg])
    have hl := lower hx hn' hnK hg
    rw [show (n:ℝ)/x=(x/n)⁻¹ by rw [inv_div],Real.log_inv] at hl
    simp only [ite_eq_right h,sub_zero]
    exact (norm_perronKernel_lt_one_le hy hu hc hH).trans (price (by rwa [abs_of_neg (Real.log_neg hy hu)]))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.half_integer_product_kernel

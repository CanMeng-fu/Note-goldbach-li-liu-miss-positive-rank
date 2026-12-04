import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

noncomputable section
open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

def bandEnvelope (N : ℕ) (c C d K : ℝ) : ℝ :=
  let L := Real.log N
  let A := Real.exp (L/c)
  let B := Real.exp (2*L/c)
  (Real.log B/A)*L + C*Real.exp (-d*Real.sqrt (Real.log A))*
    (2*Real.log B + (1+(1+K*L)*Real.log B)*Real.log (B/A))

/-- Absolute convergence of the unnormalized error on a single band entry. -/
theorem bandEnvelope_tendsto_zero {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (C K : ℝ) :
    Tendsto (fun N : ℕ => bandEnvelope N c C d K) atTop (𝓝 0) := by
  let v := fun N : ℕ => Real.log N/c
  let y := fun N : ℕ => Real.sqrt (v N)
  have hv : Tendsto v atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hc
  have hy : Tendsto y atTop atTop := Real.tendsto_sqrt_atTop.comp hv
  have hfirst : Tendsto (fun N => v N ^ 2 * Real.exp (-v N)) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hv
  have hterm (n : ℕ) : Tendsto (fun N => y N ^ n * Real.exp (-d*y N)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t ^ n * Real.exp (-d*t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n d hd
    exact h.comp hy
  have hpoly := (((hterm 2).const_mul 5).add ((hterm 4).const_mul 2)).add
    ((hterm 6).const_mul (2*K*c))
  have h := (hfirst.const_mul (2*c)).add (hpoly.const_mul C)
  simp only [mul_zero, add_zero] at h
  apply h.congr
  intro N
  have hL : Real.log N = c*v N := by dsimp [v]; field_simp
  have hB : 2*Real.log N/c = 2*v N := by dsimp [v]; ring
  have hysq : y N ^ 2 = v N := Real.sq_sqrt (div_nonneg (Real.log_natCast_nonneg _) hc.le)
  simp only [bandEnvelope]
  rw [hB, Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne']
  simp only [Real.log_exp]
  change _ = (2*v N/Real.exp (v N))*Real.log N +
    C*Real.exp (-d*y N)*(2*(2*v N)+(1+(1+K*Real.log N)*(2*v N))*(2*v N-v N))
  rw [hL, div_eq_mul_inv, ← Real.exp_neg]
  ring_nf
  rw [show y N ^ 4 = v N^2 by rw [← hysq]; ring,
      show y N ^ 6 = v N^3 by rw [← hysq]; ring, hysq]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.bandEnvelope_tendsto_zero

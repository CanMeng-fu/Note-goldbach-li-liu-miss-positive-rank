import RemoteLogRectangleScale
import RemoteUnbalancedWindowGeometry

noncomputable section
open Filter

namespace LiLiuRemoteSelberg

/-- In the low polylogarithmic product part of the true window, one endpoint
is short and the other exceeds N log N, in either order. -/
theorem eventually_low_window_orientations {h ρ : ℝ} (hh : 0<h) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ p q : ℕ, 0<p → 0<q → h*L < |Real.log p-L| → h*L < |Real.log q-L| →
        (N:ℝ)^2≤(p:ℝ)*q → (p:ℝ)*q ≤ sievedProductCutoff N ρ →
        (2*p≤N ∧ (N:ℝ)*L≤q) ∨ (2*q≤N ∧ (N:ℝ)*L≤p) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁ := (tendsto_exp_mul_div_rpow_atTop 1 h hh).comp hl
  have h₂ := (tendsto_exp_mul_div_rpow_atTop ρ h hh).comp hl
  filter_upwards [hl.eventually_ge_atTop 2,h₁.eventually_ge_atTop 1,h₂.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N hL h₁ h₂ hn
  intro L p q hp hq hbp hbq hlo hhi
  let z := Real.exp (h*L)
  have hLp : 0<L := by change 2≤L at hL; linarith only [hL]
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn' : Real.exp L=(N:ℝ) := Real.exp_log hNr
  have hz : 0<z := Real.exp_pos _
  have hr : 0<L^ρ := Real.rpow_pos_of_pos hLp _
  change 1≤z/L^(1:ℝ) at h₁
  rw [Real.rpow_one,one_le_div hLp] at h₁
  change 1≤z/L^ρ at h₂
  rw [one_le_div hr] at h₂
  have htwo : 2≤z := (show 2≤L from hL).trans h₁
  have split (t : ℕ) (ht : 0<t) (hb : h*L < |Real.log t-L|) :
      2*t≤N ∨ (N:ℝ)*z<(t:ℝ) := by
    have htr : 0<(t:ℝ) := Nat.cast_pos.mpr ht
    rcases lt_abs.mp hb with high|low
    · right
      have he := Real.exp_lt_exp.mpr (show L+h*L<Real.log t by linarith only [high])
      simpa only [Real.exp_add,hn',Real.exp_log htr,z] using he
    · left
      have he := Real.exp_lt_exp.mpr (show Real.log t+h*L<L by linarith only [low])
      rw [Real.exp_add,Real.exp_log htr,hn'] at he
      change (t:ℝ)*z<N at he
      have hs := mul_le_mul_of_nonneg_left htwo htr.le
      exact_mod_cast (show (2:ℝ)*t≤N by linarith only [hs,he])
  rcases split p hp hbp with ps|pl <;> rcases split q hq hbq with qs|ql
  · have hp' : (p:ℝ)<N := by exact_mod_cast (show p<N by omega)
    have hq' : (q:ℝ)≤N := by exact_mod_cast (show q≤N by omega)
    have hlt := (mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α:=ℝ) p)).trans_lt (mul_lt_mul_of_pos_right hp' hNr)
    nlinarith only [hlt,hlo] 
  · exact Or.inl ⟨ps,(mul_le_mul_of_nonneg_left h₁ hNr.le).trans ql.le⟩
  · exact Or.inr ⟨qs,(mul_le_mul_of_nonneg_left h₁ hNr.le).trans pl.le⟩
  · have hlt := mul_lt_mul_of_pos_left ql (mul_pos hNr hz)
    have hs := mul_le_mul_of_nonneg_right pl.le (Nat.cast_nonneg (α:=ℝ) q)
    have hu := pow_le_pow_left₀ (mul_nonneg hNr.le hr.le) (mul_le_mul_of_nonneg_left h₂ hNr.le) 2
    change (p:ℝ)*q≤((N:ℝ)*L^ρ)^2 at hhi
    nlinarith only [hlt,hs,hhi,hu]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_low_window_orientations

import RemoteScreenedImbalance
import Mathlib.NumberTheory.Chebyshev

noncomputable section
open Filter Finset

namespace LiLiuRemoteSelberg

def roughScreenLevel (N : ℕ) (h : ℝ) :=
  let L := Real.log N
  h/64*L*Real.log L

def roughScreen (N : ℕ) (h : ℝ) := Nat.primesLE ⌊roughScreenLevel N h⌋₊

/-- The entire set of primes up to a constant times log N log log N fits
simultaneously with the power-sized Möbius cutoff. -/
theorem eventually_rough_screen_fits {h : ℝ} (hh : 0<h) :
    ∀ᶠ N : ℕ in atTop, ScreenFits N h (fun _ => roughScreen N h) := by
  let L (N : ℕ) := Real.log N
  let b := h/64
  have hb : 0<b := div_pos hh (by norm_num)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hll := Real.tendsto_log_atTop.comp hl
  have hy : Tendsto (fun N => roughScreenLevel N h) atTop atTop :=
    (hl.const_mul_atTop hb).atTop_mul_atTop₀ hll
  have ht : Tendsto (fun x : ℝ => x^2*Real.exp (-(1:ℝ)*x)) atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℕ) (1:ℝ) (by norm_num)
  filter_upwards [hy.eventually_gt_atTop 1,hl.eventually_gt_atTop 1,hll.eventually_ge_atTop (1/b),
    hy.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num)),
    (ht.comp hl).eventually_le_const (show 0<1/(2*b) by positivity),
    eventually_ge_atTop (1:ℕ)] with N hy hL hlog hcount hsize hN
  let y := roughScreenLevel N h
  have hyp : 0<y := zero_lt_one.trans hy
  have hLp : 0<L N := zero_lt_one.trans hL
  have hlogp := Real.log_pos hL
  have hLy : L N≤y := by
    have h₁ := (div_le_iff₀ hb).mp hlog
    have h₂ := mul_le_mul_of_nonneg_right h₁ hLp.le
    simp only [Function.comp_apply] at h₂
    change L N≤b*L N*Real.log (L N)
    linarith only [h₂]
  have hlo : Real.log (L N)≤Real.log y := Real.log_le_log hLp hLy
  have hc : ((roughScreen N h).card:ℝ) ≤ h/8*L N := by
    rw [roughScreen,Nat.primesLE_card_eq_primeCounting]
    apply hcount.trans
    apply (div_le_iff₀ (Real.log_pos hy)).mpr
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    have h₁ := mul_le_mul_of_nonneg_right (show Real.log 4+1≤4 by linarith) hyp.le
    have h₂ := mul_le_mul_of_nonneg_left hlo (mul_nonneg (div_nonneg hh.le (by norm_num : (0:ℝ)≤8)) hLp.le)
    change (Real.log 4+1)*y≤h/8*L N*Real.log y
    dsimp only [y,roughScreenLevel,b,L] at h₁ h₂ hlogp hLp ⊢
    nlinarith only [h₁,h₂,mul_nonneg (mul_nonneg hh.le hLp.le) hlogp.le]
  have hyN : 2*y≤(N:ℝ) := by
    have hupper := Real.log_le_sub_one_of_pos hLp
    have h₁ := mul_le_mul_of_nonneg_left (show Real.log (L N)≤L N by linarith) (mul_nonneg hb.le hLp.le)
    have he : Real.exp (-(1:ℝ)*L N)=(N:ℝ)⁻¹ := by
      rw [neg_one_mul,Real.exp_neg,Real.exp_log (Nat.cast_pos.mpr hN)]
    change (L N)^2*Real.exp (-(1:ℝ)*L N)≤1/(2*b) at hsize
    rw [he,←div_eq_mul_inv] at hsize
    have h₂ := (div_le_div_iff₀ (Nat.cast_pos.mpr hN) (by positivity : 0<2*b)).mp hsize
    change 2*(b*L N*Real.log (L N))≤(N:ℝ)
    linarith only [h₁,h₂]
  intro p
  constructor
  · have h₂ : (2:ℝ)≤Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
    calc
      (2:ℝ)^_ ≤ (Real.exp 1)^(roughScreen N h).card := pow_le_pow_left₀ (by norm_num) h₂ _
      _ = Real.exp ((roughScreen N h).card:ℝ) := by rw [←Real.exp_nat_mul,mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr hc
  · intro d hd
    have h₁ := Nat.mem_primesLE.mp hd
    have h₂ := (show (d:ℝ)≤(⌊y⌋₊:ℕ) by exact_mod_cast h₁.1).trans (Nat.floor_le hyp.le)
    exact ⟨h₁.2.one_lt,by exact_mod_cast (show 2*(d:ℝ)≤(N:ℝ) by linarith only [h₂,hyN])⟩

theorem rough_screen_endpoint {N n R : ℕ} {h : ℝ} (hr : 1≤R) (hn : R^3<n)
    (hw : screenedResidual R (roughScreen N h) n≠0) :
    ⌊roughScreenLevel N h⌋₊<n.minFac ∧ ∃ a b : ℕ, R<a ∧ R<b ∧ n=a*b := by
  obtain ⟨hs,hfac⟩ := screened_residual_support hr hn hw
  have h1 : 1≤R^3 := one_le_pow₀ hr
  have hp := Nat.minFac_prime (show n≠1 by omega)
  exact ⟨lt_of_not_ge (fun hle => hs _ (Nat.mem_primesLE.mpr ⟨hle,hp⟩) (Nat.minFac_dvd n)),hfac⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_rough_screen_fits
#print axioms LiLiuRemoteSelberg.rough_screen_endpoint

import Mathlib

open Filter

namespace LiLiuRemoteSelberg

theorem eventually_power_block_range {h ρ : ℝ} (hh : 0 < h) (_hρ : 0 < ρ) (H₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, Real.exp (h*Real.log N) ≤ 2*(H:ℝ) →
      H₀ ≤ H ∧ 1 < H ∧ (h/2)*Real.log N ≤ Real.log H ∧
        2*((Real.log N)^ρ)^2 ≤ (H:ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := Real.tendsto_exp_atTop.comp (hl.const_mul_atTop hh)
  have hratio := (tendsto_exp_mul_div_rpow_atTop (ρ*2) h hh).comp hl
  filter_upwards [hl.eventually_gt_atTop 0, (hl.const_mul_atTop hh).eventually_ge_atTop (2*Real.log 2),
    he.eventually_ge_atTop (2*((max H₀ 2:ℕ):ℝ)), hratio.eventually_ge_atTop 4]
    with N hpos hlog hsize hpower
  intro H hH
  let L := Real.log N
  change 0 < L at hpos
  change 2*Real.log 2 ≤ h*L at hlog
  change 2*((max H₀ 2:ℕ):ℝ) ≤ Real.exp (h*L) at hsize
  change 4 ≤ Real.exp (h*L) / L^(ρ*2) at hpower
  have hnat : max H₀ 2 ≤ H := by
    exact_mod_cast (show ((max H₀ 2:ℕ):ℝ) ≤ H by linarith only [hsize,hH])
  have hHpos : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlogH := Real.log_le_log (Real.exp_pos _) hH
  rw [Real.log_exp,Real.log_mul (by norm_num) hHpos.ne'] at hlogH
  have hcast : L^(ρ*2) = (L^ρ)^2 := by
    rw [Real.rpow_mul hpos.le,Real.rpow_two]
  have hlarge := (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mp hpower
  rw [hcast] at hlarge
  exact ⟨by omega,by omega,by linarith only [hlog,hlogH],by linarith only [hH,hlarge]⟩

theorem eventually_product_power_budget {ε ρ C η : ℝ} (hε : 0 < ε) (_hρ : 0 < ρ)
    (hs : ε+ε+ρ=1) (_hC : 0<C) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      2*C*L*(L^ε)*(L^ρ) ≤ η*L^2 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hε).comp hl).eventually_ge_atTop (2*C/η)] with N hpos hpow
  intro L
  change 0<L at hpos
  change 2*C/η ≤ L^ε at hpow
  have hscale := (div_le_iff₀ hη).mp hpow
  have hid : L^ε * L^ε * L^ρ = L := by
    rw [← Real.rpow_add hpos,← Real.rpow_add hpos,hs,Real.rpow_one]
  calc
    _ ≤ (L^ε*η)*L*L^ε*L^ρ := by gcongr
    _ = η * L * (L^ε*L^ε*L^ρ) := by ring
    _ = _ := by rw [hid]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_power_block_range
#print axioms LiLiuRemoteSelberg.eventually_product_power_budget

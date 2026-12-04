import ConditionalGoldbach.Proofs.SpectralPerronBounds

noncomputable section
open ConditionalGoldbach Filter
open scoped Topology

namespace LiLiuRemoteSelberg

theorem perronZeroCoefficient_half_le {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 8 ≤ N) :
    perronZeroCoefficient ((N:ℝ)/2) (c/Real.log N) ≤ 6 * Real.exp (-c/3) / c := by
  let L := Real.log N
  let X := (N:ℝ)/2
  have hNr : (8:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0:ℝ) < N := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hX : 0 < X := half_pos hpos
  have hlog : 3*Real.log 2 ≤ L := by
    calc
      _ = Real.log ((2:ℝ)^3) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := Real.log_le_log (by norm_num) (by norm_num; exact hN)
  have hlogX : Real.log X = L - Real.log 2 := Real.log_div hpos.ne' (by norm_num)
  have hs : L/3 ≤ Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt hX.le, hlogX]
    linarith
  have hx : L/3 ≤ Real.log X := by rw [hlogX]; linarith
  have hp {y : ℝ} (hy : 0 < y) (hyl : L/3 ≤ Real.log y) :
      y^(-(c/L)) ≤ Real.exp (-c/3) := by
    rw [Real.rpow_def_of_pos hy]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hyl (div_nonneg hc.le hL.le)
    have he : L/3*(c/L) = c/3 := by field_simp
    linarith
  have hd : c/3 ≤ (c/L) * Real.log (Real.sqrt X) := by
    calc
      c/3 = (c/L)*(L/3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (div_nonneg hc.le hL.le)
  change ((Real.sqrt X)^(-(c/L)) + X^(-(c/L))) / _ ≤ _
  apply (div_le_iff₀ (by linarith only [hd, hc] : 0 < (c/L)*Real.log (Real.sqrt X))).mpr
  calc
    _ ≤ Real.exp (-c/3) + Real.exp (-c/3) := add_le_add (hp (Real.sqrt_pos.mpr hX) hs) (hp hX hx)
    _ = (6*Real.exp (-c/3)/c)*(c/3) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem eventually_height_log_le {K : ℝ} (_hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ K * Real.log N →
      Real.log ((N:ℝ) * (|t|+2)) ≤ 2 * Real.log N := by
  have hratio := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁ : Tendsto (fun n : ℕ => K*(Real.log n/(n:ℝ))) atTop (𝓝 0) := by
    simpa using hratio.const_mul K
  have h₂ : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul (2:ℝ)
  have h : Tendsto (fun n : ℕ => K*(Real.log n/(n:ℝ))+2/n) atTop (𝓝 0) := by
    simpa using h₁.add h₂
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ) < 1), eventually_ge_atTop 1] with N hn hN
  intro t ht
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [← mul_div_assoc, ← add_div] at hn
  have hm : |t|+2 ≤ (N:ℝ) := by linarith only [ht, (div_le_iff₀ hNr).mp hn]
  calc
    Real.log ((N:ℝ) * (|t|+2)) ≤ Real.log ((N:ℝ)^2) := by
      apply Real.log_le_log (by positivity)
      simpa [sq] using mul_le_mul_of_nonneg_left hm hNr.le
    _ = _ := by rw [Real.log_pow]; norm_num

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.perronZeroCoefficient_half_le
#print axioms LiLiuRemoteSelberg.eventually_height_log_le

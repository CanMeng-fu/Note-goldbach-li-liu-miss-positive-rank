import RemoteRectangleBand

noncomputable section
open Filter Finset

namespace LiLiuRemoteSelberg

/-- Up to determinant g floor(N/L^5), the actual local absolute mass is O(L),
uniformly for every positive g and every mask of norm at most one. -/
theorem eventually_local_band_scale {D : ℝ} (hD : 1≤D) :
    ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let T := ⌊(N:ℝ)/L^5⌋₊
      ∀ H : ℝ, H≤Real.log (3/2) → ∀ g : ℕ, 0<g → ∀ σ : ℝ, 0≤σ →
      ∀ w : ℕ→ℕ→ℝ, (∀ p q,|w p q|≤1) →
      let b := entryEdgeCoeff N D σ 0 0 w
      (∑ i∈offHeightEdges N D,∑ j∈localBandRow N D H g T i,‖b i‖*‖b j‖) ≤ 144*D^4*(1+D)^2*L := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hd := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp hl
  filter_upwards [hl.eventually_ge_atTop 1,hd.eventually_le_const zero_lt_one,eventually_ge_atTop (4:ℕ)] with N hL hsmall hN4
  intro he L T H hH g hg σ hσ w hw b
  let M := ⌊Real.exp (D*L)⌋₊
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  change 1≤L at hL
  have hLp := zero_lt_one.trans_le hL
  have hl5 : 0<L^5 := pow_pos hLp _
  have hD' := zero_lt_one.trans_le hD
  have hX : 1<Real.exp (D*L) := Real.one_lt_exp_iff.mpr (mul_pos hD' hLp)
  have hM : N≤M := Nat.le_floor ((Real.exp_log hn).symm.le.trans
    (Real.exp_le_exp.mpr (le_mul_of_one_le_left hLp.le hD)))
  have hMr : 0<(M:ℝ) := hn.trans_le (Nat.cast_le.mpr hM)
  have hlog := (Real.log_le_log hMr (Nat.floor_le (Real.exp_pos (D*L)).le)).trans_eq (Real.log_exp _)
  have hlog' : 1+Real.log M≤(1+D)*L := by linarith only [hlog,hL]
  change L^5*Real.exp (-L) ≤ 1 at hsmall
  rw [Real.exp_neg,show Real.exp L=(N:ℝ) from Real.exp_log hn,←div_eq_mul_inv,div_le_one hn] at hsmall
  have hT : 2*(T:ℝ)+1≤3*((N:ℝ)/L^5) := by
    have hs : 1≤(N:ℝ)/L^5 := (one_le_div hl5).mpr hsmall
    have hf : (T:ℝ)≤(N:ℝ)/L^5 := Nat.floor_le (by positivity)
    linarith only [hs,hf]
  let : NeZero N := ⟨by omega⟩
  apply (local_band_mass (T:=T) he hN4 hM hX hH hg hσ w hw).trans
  calc
    _ ≤ 48*(3*((N:ℝ)/L^5))*(D*L)^4*((1+D)*L)^2/(N:ℝ) := by
      change 48*(2*(T:ℝ)+1)*(Real.log M)^4*(1+Real.log M)^2/(N:ℝ)≤_
      gcongr
    _ = _ := by field_simp; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_local_band_scale

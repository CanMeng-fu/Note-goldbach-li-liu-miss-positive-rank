import RemoteRaisedFactorGrid

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def firstFactorCap (N : ℕ) (δ h η : ℝ) :=
  ⌈Real.exp ((1+δ/2+min ((h/4)/4) (1/8)+η)*Real.log N)⌉₊

theorem eventually_raised_factor_deletion {D H h δ ρ c η a : ℝ}
    (hD : 1≤D) (hH : 0≤H) (hh : 0<h) (hδ : 0<δ) (hc : 0<c) (hη : 0<η) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let R := factorCutoff N (h/4)
      let U := firstFactorCap N δ h η
      ∀ V r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ i, |t i|≤H*L) → ∀ z : EuclideanSpace ℂ (Fin r),
        ‖midpointDiscrepancy N M A (longResidueCoeff X (fun i => line (c/L) (t i)) z) (smoothPrimeRow X (c/L) t z)
          (shiftWindowEnvelope N M δ ρ h) (raisedFactorRow N R U V)‖ ≤ a*‖z‖^2 := by
  let C := 608*(4/Real.log 2)*(1+H)*(D+δ+6)^4
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0<C := by dsimp [C]; positivity
  have ht : Tendsto (fun x : ℝ => x^10*Real.exp (-η*x)) atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10:ℕ) η hη
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_reflected_shift_scale hD hh c,(ht.comp hl).eventually_le_const (div_pos ha hC)] with N hs hlim
  intro L X M A R U V r hr t htt z
  obtain ⟨hN,hL1,hsig,_,hsmall,hlogs⟩ := hs
  change 2*A<N at hsmall
  have hL : 0<L := zero_lt_one.trans_le hL1
  by_cases hA : 1≤A
  swap
  · have hemp : shortShiftPrimes N A=∅ := by
      unfold shortShiftPrimes; rw [Icc_eq_empty_of_lt (by omega : A<1)]; simp
    simpa [midpointDiscrepancy,hemp] using mul_nonneg ha.le (sq_nonneg ‖z‖)
  let s := min ((h/4)/4) (1/8)
  let B := (D+δ+6)*L
  let Y := Real.exp ((2+δ)*L)
  have hB : 1≤B := one_le_mul_of_one_le_of_one_le (by linarith only [hD,hδ]) hL1
  have hBl : (D+3)*L≤B := mul_le_mul_of_nonneg_right (by linarith only [hδ]) hL.le
  have hYl : (2+δ)*L≤B := mul_le_mul_of_nonneg_right (by linarith only [hD]) hL.le
  have hUl : Real.exp ((1+δ/2+s+η)*L)≤(U:ℝ) := Nat.le_ceil _
  have hU : 0<U := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hUl)
  have hR : (R:ℝ)≤Real.exp (s*L) := Nat.floor_le (Real.exp_pos _).le
  have hsY : Real.sqrt Y=Real.exp ((1+δ/2)*L) := by dsimp only [Y]; rw [←Real.exp_half]; congr 1; ring
  have hratio : (R:ℝ)*Real.sqrt Y/U≤Real.exp (-η*L) := by
    rw [hsY,div_le_iff₀ (Nat.cast_pos.mpr hU)]
    calc
      _ ≤ Real.exp (s*L)*Real.exp ((1+δ/2)*L) := by gcongr
      _ = Real.exp (-η*L)*Real.exp ((1+δ/2+s+η)*L) := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hL)
  have hx : 1≤Real.log X := by dsimp only [X]; rw [Real.log_exp]; exact one_le_mul_of_one_le_of_one_le hD hL1
  have hgrid := raised_factor_grid_bound (ρ:=ρ) (h:=h) hN hsmall hU R V r hX hx (div_nonneg hc.le hL.le) hsig
    (mul_nonneg hH hL.le) hB hδ hYl
    (fun p hp => ((hlogs p hp 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)).1).trans hBl)
    (fun j hj => ((hlogs 1 (mem_Icc.mpr ⟨le_rfl,hA⟩) j hj).2.1).trans hBl) t htt z
  apply hgrid.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖z‖)
  have h1 : 1+H*L≤(1+H)*L := by linarith only [hL1]
  have h2 : 1+Real.log A≤2*L := by
    have hw : Real.log A≤L := Real.log_le_log (Nat.cast_pos.mpr hA) (Nat.cast_le.mpr (by omega : A≤N))
    linarith only [hw,hL1]
  change L^10*Real.exp (-η*L)≤a/C at hlim
  calc
    _ ≤ (76*(4/Real.log 2)*((1+H)*L)*B^4*(2*L^2)^2*(2*L))*Real.exp (-η*L) := by gcongr
    _ = (L^10*Real.exp (-η*L))*C := by dsimp only [B,C]; ring
    _ ≤ _ := (le_div_iff₀ hC).mp hlim

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_raised_factor_deletion

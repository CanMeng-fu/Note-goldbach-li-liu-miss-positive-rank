import RemoteMidpointVariation
import RemoteShiftAbel
import RemotePrimeImbalanceTransfer

noncomputable section
open Filter Finset ConditionalGoldbach
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def midpointDiscrepancy (N M A : ℕ) (f F : ℕ→ℂ) (W d : ℕ→ℕ→ℝ) : ℂ :=
  ∑ p∈shortShiftPrimes N A, ∑ j∈Icc 1 (M+1),f p*((W p (j*N+p)*d p j:ℝ):ℂ)*conj (F (j*N))

private theorem midpoint_prefix_price {D H h a : ℝ} (hD : 1≤D) (hH : 0≤H) (hh : 0<h) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ r : ℕ, (r:ℝ)≤2*L^2 →
        38*Real.exp (h/4*L)*(1+H*L)*((D+3)*L)^3*(r:ℝ)^2*(Real.sqrt A/Real.sqrt N)≤a := by
  let C := 152*(1+H)*(D+3)^3
  have hC : 0<C := by dsimp only [C]; positivity
  have ht : Tendsto (fun x : ℝ => x^8*Real.exp (-(h/4)*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8:ℕ) (h/4) (by positivity)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(ht.comp hl).eventually_le_const (div_pos ha hC),hl.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with N hb hL hn
  intro L A r hr
  change L^8*Real.exp (-(h/4)*L)≤a/C at hb
  have hp : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hd : Real.sqrt A/Real.sqrt N≤Real.exp (-(h/2)*L) := by
    apply (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Nat.floor_le (Real.exp_pos ((1-h)*L)).le))
      (Real.sqrt_nonneg (N:ℝ))).trans_eq
    have hs : Real.sqrt N=Real.exp (L/2) := by rw [Real.exp_half,Real.exp_log hp]
    rw [←Real.exp_half,hs,←Real.exp_sub]; congr 1; ring
  have hc : 1+H*L≤(1+H)*L := by linarith only [show 1≤L from hL]
  have he : Real.exp (h/4*L)*Real.exp (-(h/2)*L)=Real.exp (-(h/4)*L) := by rw [←Real.exp_add]; congr 1; ring
  calc
    _ ≤ 38*Real.exp (h/4*L)*((1+H)*L)*((D+3)*L)^3*(2*L^2)^2*Real.exp (-(h/2)*L) := by gcongr
    _ = (L^8*(Real.exp (h/4*L)*Real.exp (-(h/2)*L)))*C := by dsimp only [C]; ring
    _ ≤ _ := by rw [he]; exact (le_div_iff₀ hC).mp hb

/-- Every component whose partial sums in each reflected row are bounded by
N^(h/4) is negligible with the full varying prime coefficients and window. -/
theorem eventually_midpoint_prefix_small {D H h δ ρ c a : ℝ} (hD : 1≤D) (hH : 0≤H) (hh : 0<h)
    (hδ : 0<δ) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ j, |t j|≤H*L) → ∀ z : EuclideanSpace ℂ (Fin r),
      ∀ d : ℕ→ℕ→ℝ, (∀ p∈shortShiftPrimes N A, ∀ J : ℕ, |∑ j∈Icc 1 J,d p j|≤Real.exp (h/4*L)) →
        ‖midpointDiscrepancy N M A (longResidueCoeff X (fun j => line (c/L) (t j)) z)
          (smoothPrimeRow X (c/L) t z) (shiftWindowEnvelope N M δ ρ h) d‖≤a*‖z‖^2 := by
  filter_upwards [eventually_reflected_shift_scale hD hh c,midpoint_prefix_price hD hH hh ha] with N hs hprice
  intro L X M A r hr t ht z d hd
  obtain ⟨hn,hL1,hsig,hAM,hsmall,hlogs⟩ := hs
  let B := (D+3)*L
  let T := H*L
  let Y := Real.exp (h/4*L)
  let C := 19*Y*(1+T)*B^3*(r:ℝ)^2*‖z‖^2/Real.sqrt N
  let W := shiftWindowEnvelope N M δ ρ h
  let F := smoothPrimeRow X (c/L) t z
  let f := longResidueCoeff X (fun j => line (c/L) (t j)) z
  have hn' : 0<N := by omega
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hB : 1≤B := by dsimp only [B]; nlinarith only [hD,hL1,mul_nonneg (sub_nonneg.mpr hD) hL.le]
  have hT : 0≤T := mul_nonneg hH hL.le
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hL)
  have hx : 1≤Real.log X := by dsimp only [X]; rw [Real.log_exp]; exact one_le_mul_of_one_le_of_one_le hD hL1
  have hy : 0<Y := Real.exp_pos _
  have hC : 0≤C := by dsimp only [C]; positivity
  have row (p : ℕ) (hp : p∈shortShiftPrimes N A) :
      ‖∑ j∈Icc 1 (M+1),f p*((W p (j*N+p)*d p j:ℝ):ℂ)*conj (F (j*N))‖≤C*(Real.sqrt p)⁻¹ := by
    have hp₁ := (mem_filter.mp hp).1
    have logs := hlogs p hp₁
    have hbp : Real.log p≤B := (logs 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
    have hF := midpoint_row_variation hn' hX hx (div_nonneg hc.le hL.le) hsig hT hB t ht z
      (fun j hj => (logs j hj).2.1)
    have hA := reflected_abel_bound (J:=M) (d p) (fun j => W p (j*N+p)) (fun j => F (j*N))
      hy.le (hd p hp) (fun j => shift_window_envelope_abs_le hδ N M ρ h p (j*N+p)) (by positivity)
      hF.1 (shift_envelope_step_variation (ρ:=ρ) (h:=h) hL hδ M p M) hF.2
    have hshort := short_row_norm hX (div_nonneg hc.le hL.le) t z hbp
    have hid (j : ℕ) : f p*((W p (j*N+p)*d p j:ℝ):ℂ)*conj (F (j*N)) =
        f p*((d p j:ℂ)*(W p (j*N+p):ℂ)*conj (F (j*N))) := by push_cast; ring
    simp only [hid,←mul_sum,norm_mul]
    apply (mul_le_mul hshort hA (norm_nonneg _) (by positivity)).trans
    have hm : 0≤(1+T)*B-1 := by nlinarith only [hB,mul_nonneg hT (zero_le_one.trans hB)]
    have hcoef : 0≤3*Y*(r:ℝ)^2*‖z‖^2*B^2/(Real.sqrt N*Real.sqrt p) := by positivity
    have hcorr := mul_nonneg hcoef hm
    dsimp only [C]
    linear_combination hcorr
  have hsum : (∑ p∈shortShiftPrimes N A,(Real.sqrt p)⁻¹)≤2*Real.sqrt A :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)).trans (inv_sqrt_prefix A)
  apply (norm_sum_le ..).trans ((sum_le_sum row).trans ?_)
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left hsum hC).trans
  have hb := mul_le_mul_of_nonneg_right (hprice r hr) (sq_nonneg ‖z‖)
  change 38*Y*(1+T)*B^3*(r:ℝ)^2*(Real.sqrt A/Real.sqrt N)*‖z‖^2 ≤ a*‖z‖^2 at hb
  exact (le_of_eq (by dsimp only [C]; ring)).trans hb

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_midpoint_prefix_small

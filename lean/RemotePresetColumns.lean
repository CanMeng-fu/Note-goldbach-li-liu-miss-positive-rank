import RemoteSelbergLongColumns
import RemoteExactPerronCost
import RemoteGainDecay

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

private theorem eventually_column_three :
    ∀ᶠ c : ℝ in atTop, ∀ K : ℝ, 0≤K → ∀ᶠ N : ℕ in atTop,
      ∀ (_ : NeZero N), Even N → GRH N → ∀ t : ℝ, |t|≤K*Real.log N →
        ‖oddSample (fun χ : Character N => logDerivative χ (line (c/Real.log N) t))‖ ≤
          3*Real.log N := by
  obtain ⟨C,hC,h⟩ := eventually_shortSample_error
  filter_upwards [eventually_ge_atTop (max 12 C)] with c hc
  have hc12 := (le_max_left ..).trans hc
  have hCc := (le_max_right ..).trans hc
  have hcp : 0<c := by linarith
  intro K hK
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h c hc12 K hK 1 zero_lt_one,ht.eventually_ge_atTop c,
    eventually_ge_atTop (4:ℕ)] with N herr hL hn
  intro inst he hg t hheight
  let L := Real.log N
  let s := line (c/L) t
  let G := oddSample (fun χ : Character N => logDerivative χ s)
  let P := oddSample (shortSample N s)
  have hl : 0<L := hcp.trans_le hL
  have hm : C*Real.exp (-c/3)/c≤1 := (div_le_one hcp).mpr
    ((mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by linarith))).trans hCc)
  have hp := shortSample_norm_le he hn (div_pos hcp hl) ((div_le_one hl).mpr hL) t
  change ‖P‖ ≤ 4/(c/L) at hp
  have h4 : 4/(c/L)≤L := (div_le_iff₀ (div_pos hcp hl)).mpr (by
    rw [show L*(c/L)=c by field_simp]; linarith)
  have hdiff := herr inst he hg t hheight
  change ‖G-P‖ ≤ (C*Real.exp (-c/3)/c+1)*L at hdiff
  have htri := norm_add_le (G-P) P
  rw [sub_add_cancel] at htri
  change ‖G‖≤3*L
  linarith only [htri,hp,h4,hdiff,mul_le_mul_of_nonneg_right hm hl.le]

/-- Predetermining any D>4 still models the true odd-character columns
within an arbitrary fraction of the frozen model gain, for large c. -/
theorem eventually_preset_columns {D η : ℝ} (hD : 4<D) (hη : 0<η) :
    ∀ᶠ c : ℝ in atTop, ∀ K : ℝ, 0≤K → ∀ᶠ N : ℕ in atTop,
      ∀ (_ : NeZero N), Even N → GRH N → ∀ t : ℝ, |t|≤K*Real.log N →
        let s := line (c/Real.log N) t
        let G := oddSample (fun χ : Character N => logDerivative χ s)
        ‖G‖≤3*Real.log N ∧ ‖G-oddSample (longSample N D s)‖≤ η*modelGain c*Real.log N := by
  obtain ⟨C,hC,htr⟩ := odd_character_truncation
  have hDp : 0<D := by linarith
  have hdec := eventually_exp_le_modelGain (b:=D/2) (by linarith : 2<D/2)
    (show 0<3+2*C by positivity) (half_pos hη)
  filter_upwards [eventually_column_three,hdec,eventually_ge_atTop (1:ℝ)] with c hcol hdec hc1
  have hc := zero_lt_one.trans_le hc1
  let e := η*modelGain c
  have hepos : 0<e := mul_pos hη (modelGain_pos hc)
  intro K hK
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hcol K hK,eventually_height_log_le hK,ht.eventually_ge_atTop c,
    ht.eventually_ge_atTop (64/e),eventually_ge_atTop (4:ℕ),
    eulerSize_sublog (e/40) (by positivity)] with N hG htN hLc h64 hn hEuler
  intro inst he hg t hheight s G
  let L := Real.log N
  let X := Real.exp (D*L)
  let H := C*Real.log ((N:ℝ)*(|t|+2))
  let g := fun χ : Character N => logDerivative χ s
  let p := longSample N D s
  have hl : 0<L := hc.trans_le hLc
  have hX : 2≤X := by
    have hDL : 1≤D*L := one_le_mul_of_one_le_of_one_le (by linarith) (hc1.trans hLc)
    linarith only [Real.add_one_le_exp (D*L),hDL]
  have hE : 0≤eulerSize N := sum_nonneg fun i _ => div_nonneg (Real.log_natCast_nonneg i) (Real.sqrt_nonneg _)
  have hNr : (4:ℝ)≤N := by exact_mod_cast hn
  have hH : 0≤H := by
    apply mul_nonneg hC.le (Real.log_nonneg _)
    nlinarith only [hNr,mul_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) (abs_nonneg t)]
  have herr (χ : Character N) (hχ : χ∈oddCharacters N) :
      ‖g χ-p χ‖ ≤ perronZeroCoefficient X (c/L)*(‖g χ‖+H)+(16+10*eulerSize N) := by
    have hh := htr hn hg χ hχ hX (div_pos hc hl) ((div_le_one hl).mpr hLc) t
    rw [show ∀ x y : ℂ, -x-y = -(x+y) from fun _ _ => by ring,norm_neg] at hh
    simpa only [g,p,longSample,X,s,H,L,sub_neg_eq_add,add_assoc] using hh
  have hcoeff := perronZeroCoefficient_exp_le hc hDp hl
  have hfac : 4/(D*c)≤1 := (div_le_one (mul_pos hDp hc)).mpr
    (by nlinarith only [hD,mul_nonneg hDp.le (sub_nonneg.mpr hc1)])
  have ha : perronZeroCoefficient X (c/L) ≤ Real.exp (-(D/2)*c) := by
    rw [show -(D/2)*c = -D*c/2 by ring]
    exact hcoeff.trans (mul_le_of_le_one_left (Real.exp_pos _).le hfac)
  have h := oddSample_error_of_anchor he hn g p g
    (perronZeroCoefficient_nonneg (by linarith : 1<X) (div_pos hc hl)) hH (by positivity) herr
  have hGN := hG inst he hg t hheight
  change ‖oddSample g‖≤3*L at hGN
  have hH' : H≤2*C*L := by
    have hlog := mul_le_mul_of_nonneg_left (htN t hheight) hC.le
    change C*Real.log ((N:ℝ)*(|t|+2))≤C*(2*L) at hlog
    linarith only [hlog]
  have hprod := mul_le_mul ha (show ‖oddSample g‖+H≤(3+2*C)*L by linarith only [hGN,hH'])
    (add_nonneg (norm_nonneg _) hH) (Real.exp_pos _).le
  have hEL := (div_le_iff₀ hepos).mp h64
  change 64≤L*e at hEL
  change eulerSize N≤e/40*L at hEuler
  refine ⟨hGN,?_⟩
  change ‖oddSample g-oddSample p‖≤e*L
  change (3+2*C)*Real.exp (-(D/2)*c)≤η/2*modelGain c at hdec
  dsimp only [e] at *
  linarith only [h,hprod,mul_le_mul_of_nonneg_right hdec hl.le,hEL,hEuler]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_preset_columns

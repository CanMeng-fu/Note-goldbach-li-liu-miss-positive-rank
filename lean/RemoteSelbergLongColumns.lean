import RemoteSelbergSampleGrid
import RemoteSelbergLongCutoff
import RemoteSelbergNarrowComparison
import RemoteSelbergNormMajorant

noncomputable section
open ConditionalGoldbach Filter LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

/-- The negative Selberg polynomial sampled at the fixed conductor exponent D. -/
def longSample (N : ℕ) (D : ℝ) (s : ℂ) (χ : Character N) : ℂ :=
  -smoothedDirichletPolynomial χ (Real.exp (D*Real.log N)) (1/2+s)

/-- The normalized true columns are bounded by a fixed multiple of log N
throughout the specified height range. -/
theorem eventually_trueColumn_norm_le {c K : ℝ} (hc : 12 ≤ c) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, |t| ≤ K*Real.log N →
        ‖oddSample (fun χ : Character N => logDerivative χ (line (c/Real.log N) t))‖ ≤
          B*Real.log N := by
  obtain ⟨C,hC,hs⟩ := eventually_shortSample_error
  have hc0 : 0 < c := by linarith
  refine ⟨C*Real.exp (-c/3)/c+2,by positivity,?_⟩
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hs c hc K hK 1 zero_lt_one, eventually_ge_atTop (4:ℕ),
    htend.eventually_ge_atTop c] with N herr hN hL
  intro inst he hg t ht
  let L := Real.log (N:ℝ)
  let s := line (c/L) t
  have hl : 0 < L := hc0.trans_le hL
  have hp := shortSample_norm_le he hN (div_pos hc0 hl) ((div_le_one hl).mpr hL) t
  have hshort : 4/(c/L) ≤ L := by
    rw [div_div_eq_mul_div, div_le_iff₀ hc0]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ c-4) hl.le]
  let G := oddSample (fun χ : Character N => logDerivative χ s)
  let P := oddSample (shortSample N s)
  have hgP : ‖G-P‖ ≤ (C*Real.exp (-c/3)/c+1)*L := herr inst he hg t ht
  have hP : ‖P‖ ≤ L := hp.trans hshort
  have htri := norm_add_le (G-P) P
  rw [sub_add_cancel] at htri
  change ‖G‖ ≤ (C*Real.exp (-c/3)/c+2)*L
  linarith only [htri,hgP,hP]

/-- Poisson-kernel comparison with a fixed wider line controls every positive
line parameter, including the interval just inside the frozen Hardy strip. -/
theorem eventually_trueColumn_norm_le_positive {c K : ℝ} (hc : 0<c) (hK : 0≤K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, |t| ≤ K*Real.log N →
        ‖oddSample (fun χ : Character N => logDerivative χ (line (c/Real.log N) t))‖ ≤ B*Real.log N := by
  let u := max 12 c
  have hu : 12 ≤ u := le_max_left .. 
  have hcu : c ≤ u := le_max_right ..
  obtain ⟨B,hB,hanchor⟩ := eventually_trueColumn_norm_le hu hK
  obtain ⟨C,hC,hcompare⟩ := odd_character_narrow_truncation
  let A := (6*Real.exp (-c/3)/c)*(u/c)
  have hu0 := hc.trans_le hcu
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A*(B+2*C)+26+4/c,by positivity,?_⟩
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hanchor, eventually_height_log_le hK, eulerSize_sublog 1 zero_lt_one,
    htend.eventually_ge_atTop u,eventually_ge_atTop (8:ℕ)] with N hcol hheight hE hL hn
  intro inst he hg t ht
  let L := Real.log (N:ℝ)
  change u ≤ L at hL
  have hnR : (8:ℝ) ≤ N := by exact_mod_cast hn
  have hLp : 0<L := hu0.trans_le hL
  have hL1 : 1≤L := by linarith only [hu,hL]
  have hσ := div_pos hc hLp
  have hr := div_le_div_of_nonneg_right hcu hLp.le
  have hr1 := (div_le_one hLp).mpr hL
  let g := fun χ : Character N => logDerivative χ (line (c/L) t)
  let p := shortSample N (line (c/L) t)
  let v := fun χ : Character N => logDerivative χ (line (u/L) t)
  have hrat : u/L/(c/L) = u/c := by field_simp
  have hcoef : perronZeroCoefficient ((N:ℝ)/2) (c/L)*(u/L/(c/L)) ≤ A := by
    rw [hrat]
    exact mul_le_mul_of_nonneg_right (perronZeroCoefficient_half_le hc hn) (div_nonneg hu0.le hc.le)
  have hcoef0 : 0≤perronZeroCoefficient ((N:ℝ)/2) (c/L)*(u/L/(c/L)) :=
    mul_nonneg (perronZeroCoefficient_nonneg (by linarith only [hnR] : 1 < (N:ℝ)/2) hσ)
      (div_nonneg (div_nonneg hu0.le hLp.le) hσ.le)
  have herr (χ) (hx : χ∈oddCharacters N) : ‖g χ-p χ‖ ≤ A*(‖v χ‖+2*C*L)+26*L := by
    have h := hcompare (by omega : 4≤N) hg χ hx (by linarith only [hnR] : 2≤(N:ℝ)/2)
      hσ hr hr1 t
    have hnorm : ‖g χ-p χ‖ = ‖-logDerivative χ (line (c/L) t)-
        smoothedDirichletPolynomial χ ((N:ℝ)/2) (1/2+line (c/L) t)‖ := by
      dsimp only [g,p,shortSample]
      rw [sub_neg_eq_add,←norm_neg,neg_add,sub_eq_add_neg]
    rw [hnorm]
    apply h.trans
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (hheight t ht) hC.le) ‖v χ‖) hcoef0
    have h2 := mul_le_mul_of_nonneg_right hcoef (show 0≤‖v χ‖+C*(2*L) by positivity)
    change eulerSize N ≤ 1*L at hE
    change _*(‖v χ‖+C*Real.log ((N:ℝ)*(|t|+2)))+16+10*eulerSize N ≤ _
    linarith only [h1,h2,hL1,hE]
  have hdiff := oddSample_error_of_anchor he (by omega : 4≤N) g p v hA.le
    (show 0≤2*C*L by positivity) (show 0≤26*L by positivity) herr
  have hP := shortSample_norm_le he (by omega : 4≤N) hσ (hr.trans hr1) t
  change ‖oddSample p‖ ≤ 4/(c/L) at hP
  rw [show 4/(c/L)=(4/c)*L by field_simp] at hP
  have htri := norm_add_le (oddSample g-oddSample p) (oddSample p)
  rw [sub_add_cancel] at htri
  have hb := mul_le_mul_of_nonneg_left (hcol inst he hg t ht) hA.le
  change A*‖oddSample v‖ ≤ A*(B*L) at hb
  change ‖oddSample g‖ ≤ (A*(B+2*C)+26+4/c)*L
  linarith only [htri,hdiff,hP,hb]

private theorem relative_error_of_true_norm {N : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (g p : Character N → ℂ) {a H e : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4)
    (hH : 0 ≤ H) (he' : 0 ≤ e)
    (herr : ∀ χ ∈ oddCharacters N, ‖g χ-p χ‖ ≤ a*(‖g χ‖+H)+e) :
    ‖oddSample g-oddSample p‖ ≤ 2*(a*(‖oddSample g‖+H)+e) := by
  let G := oddSample g
  let P := oddSample p
  let E := ‖G-P‖
  have h := (oddSample_relative_absorption he hN g p ha (by linarith) hH he' herr).2
  have habs : E*(1-a) ≤ a*(‖P‖+H)+e := (le_div_iff₀ (by linarith)).mp h
  have htri : ‖P‖ ≤ E+‖G‖ := by
    have ht := norm_add_le (P-G) G
    simpa only [sub_add_cancel, norm_sub_rev P G,E] using ht
  have nonneg : 0 ≤ E := norm_nonneg _
  change E ≤ 2*(a*(‖G‖+H)+e)
  nlinarith only [habs,mul_le_mul_of_nonneg_left htri ha,
    mul_le_mul_of_nonneg_right ha' nonneg]

/-- Choosing a single exponent D before the conductor tends to infinity
gives any prescribed normalized column accuracy, uniformly in the height. -/
theorem exists_longSample_error_positive {c K ε : ℝ} (hc : 0<c) (hK : 0 ≤ K) (hε : 0 < ε)
    (Dmin : ℝ := 1) :
    ∃ D : ℝ, Dmin ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, |t| ≤ K*Real.log N →
        let s := line (c/Real.log N) t
        ‖oddSample (fun χ : Character N => logDerivative χ s) - oddSample (longSample N D s)‖ ≤
          ε*Real.log N := by
  obtain ⟨B,hB,hg_bound⟩ := eventually_trueColumn_norm_le_positive hc hK
  obtain ⟨C,hC,htr⟩ := odd_character_truncation
  let U := B+2*C
  have hU : 0 < U := by dsimp [U]; positivity
  let η := min (1/4:ℝ) (ε/(4*U))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨D,hD,hcut⟩ := exists_long_cutoff hc η hη Dmin
  refine ⟨D,hD,?_⟩
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg_bound, eventually_height_log_le hK, eventually_ge_atTop (4:ℕ),
    htend.eventually_ge_atTop (max 1 c), htend.eventually_ge_atTop (128/ε),
    eulerSize_sublog (ε/80) (by positivity)] with N hcol hheight hn hL hLarge hEuler
  intro inst he hg t ht s
  let L := Real.log (N:ℝ)
  let X := Real.exp (D*L)
  let a := perronZeroCoefficient X (c/L)
  let H := C*Real.log ((N:ℝ)*(|t|+2))
  let g := (fun χ : Character N => logDerivative χ s)
  let p := longSample N D s
  have hLc : c ≤ L := (le_max_right ..).trans hL
  have hL1 : 1 ≤ L := (le_max_left ..).trans hL
  have hl : 0 < L := hc.trans_le hLc
  have hσ := div_pos hc hl
  obtain ⟨hX,ha⟩ := hcut hL1
  have hX' : 2 ≤ X := hX
  have ha' : a ≤ η := ha
  have ha0 : 0 ≤ a := perronZeroCoefficient_nonneg (by linarith : 1 < X) hσ
  have ha4 := ha'.trans (min_le_left _ _)
  have hUbound : a*U ≤ ε/4 := by
    have hq := (le_div_iff₀ (by positivity : 0 < 4*U)).mp (ha'.trans (min_le_right _ _))
    linarith only [hq]
  have hNr : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hH : 0 ≤ H := by
    apply mul_nonneg hC.le (Real.log_nonneg _)
    nlinarith only [hNr,mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (abs_nonneg t)]
  have hE : 0 ≤ eulerSize N := Finset.sum_nonneg (fun i _ => div_nonneg
    (Real.log_natCast_nonneg i) (Real.sqrt_nonneg _))
  have herr (χ : Character N) (hχ : χ ∈ oddCharacters N) :
      ‖g χ-p χ‖ ≤ a*(‖g χ‖+H)+(16+10*eulerSize N) := by
    have h := htr hn hg χ hχ hX' hσ ((div_le_one hl).mpr hLc) t
    rw [show ∀ x y : ℂ, -x-y = -(x+y) from fun _ _ => by ring,norm_neg] at h
    simpa only [g,p,longSample,X,s,L,a,H,sub_neg_eq_add,add_assoc] using h
  have hdiff := relative_error_of_true_norm he hn g p ha0 ha4 hH (by positivity) herr
  have hhead : ‖oddSample g‖+H ≤ U*L := by
    have hgb : ‖oddSample g‖ ≤ B*L := hcol inst he hg t ht
    have hhb := mul_le_mul_of_nonneg_left (hheight t ht) hC.le
    change ‖oddSample g‖ + C*Real.log ((N:ℝ)*(|t|+2)) ≤ (B+2*C)*L
    change C*Real.log ((N:ℝ)*(|t|+2)) ≤ C*(2*L) at hhb
    linarith only [hgb,hhb]
  have hprod : a*(‖oddSample g‖+H) ≤ (ε/4)*L := calc
    _ ≤ a*(U*L) := mul_le_mul_of_nonneg_left hhead ha0
    _ = (a*U)*L := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hUbound hl.le
  have h128 : 128 ≤ L*ε := (div_le_iff₀ hε).mp hLarge
  change eulerSize N ≤ ε/80*L at hEuler
  change ‖oddSample g-oddSample p‖ ≤ ε*L
  linarith only [hdiff,hprod,hEuler,h128]

theorem exists_longSample_error {c K ε : ℝ} (hc : 12 ≤ c) (hK : 0 ≤ K) (hε : 0 < ε)
    (Dmin : ℝ := 1) :
    ∃ D : ℝ, Dmin ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, |t| ≤ K*Real.log N →
        let s := line (c/Real.log N) t
        ‖oddSample (fun χ : Character N => logDerivative χ s) - oddSample (longSample N D s)‖ ≤
          ε*Real.log N :=
  exists_longSample_error_positive (by linarith) hK hε Dmin

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_trueColumn_norm_le
#print axioms LiLiuRemoteSelberg.exists_longSample_error_positive
#print axioms LiLiuRemoteSelberg.eventually_trueColumn_norm_le_positive
#print axioms LiLiuRemoteSelberg.exists_longSample_error

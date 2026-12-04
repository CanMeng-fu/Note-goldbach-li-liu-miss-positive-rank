import RemoteSelbergLongColumns

noncomputable section
open ConditionalGoldbach Filter LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

theorem fixed_coefficient_le {c D L : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hL : 1 ≤ L) :
    perronZeroCoefficient (Real.exp (D*L)) (c/L) ≤ 4/(D*c) := by
  have hLp := zero_lt_one.trans_le hL
  have hDp := zero_lt_one.trans_le hD
  have hX : 1 ≤ Real.exp (D*L) := (Real.one_lt_exp_iff.mpr (mul_pos hDp hLp)).le
  have hn : -(c/L) ≤ 0 := neg_nonpos.mpr (div_nonneg hc.le hLp.le)
  have ha := Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_sqrt.mpr hX) hn
  have hb := Real.rpow_le_one_of_one_le_of_nonpos hX hn
  have hden : c/L * Real.log (Real.sqrt (Real.exp (D*L))) = D*c/2 := by
    rw [Real.log_sqrt (Real.exp_pos _).le,Real.log_exp]
    field_simp
  unfold perronZeroCoefficient
  rw [hden,div_le_iff₀ (by positivity)]
  have hcancel : (4/(D*c))*(D*c/2)=2 := by field_simp; norm_num
  linarith only [ha,hb,hcancel]

/-- A fixed power cutoff has uniformly bounded normalized column norms at
every bounded logarithmic height. -/
theorem eventually_longColumn_norm_fixed {c K D : ℝ} (hc : 0<c) (hK : 0≤K) (hD : 1≤D) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, |t| ≤ K*Real.log N →
        ‖oddSample (longSample N D (line (c/Real.log N) t))‖ ≤ B*Real.log N := by
  obtain ⟨F,hF,htrue⟩ := eventually_trueColumn_norm_le_positive hc hK
  obtain ⟨C,hC,htr⟩ := odd_character_truncation
  let A := 4/(D*c)
  have hDp := zero_lt_one.trans_le hD
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨F + A*(F+2*C)+26,by positivity,?_⟩
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [htrue,eventually_height_log_le hK,eventually_ge_atTop (4:ℕ),
      htend.eventually_ge_atTop (max 1 c),eulerSize_sublog 1 zero_lt_one]
    with N hcol hheight hn hL hEuler
  intro inst he hg t ht
  let L := Real.log (N:ℝ)
  let s := line (c/L) t
  let X := Real.exp (D*L)
  let g := fun χ : Character N => logDerivative χ s
  let p := longSample N D s
  have hLc : c ≤ L := (le_max_right ..).trans hL
  have hL1 : 1 ≤ L := (le_max_left ..).trans hL
  have hl := hc.trans_le hLc
  have hDL := one_le_mul_of_one_le_of_one_le hD hL1
  have hX : 2 ≤ X := by dsimp [X]; linarith only [hDL,Real.add_one_le_exp (D*L)]
  have ha : perronZeroCoefficient X (c/L) ≤ A := fixed_coefficient_le hc hD hL1
  have hgb : ‖oddSample g‖ ≤ F*L := hcol inst he hg t ht
  have hσ := div_pos hc hl
  have hNr : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hH : 0 ≤ C*Real.log ((N:ℝ)*(|t|+2)) := by
    apply mul_nonneg hC.le (Real.log_nonneg _)
    nlinarith only [hNr,mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (abs_nonneg t)]
  have hE : 0 ≤ eulerSize N := Finset.sum_nonneg (fun i _ => div_nonneg
    (Real.log_natCast_nonneg i) (Real.sqrt_nonneg _))
  have herr (χ : Character N) (hχ : χ ∈ oddCharacters N) :
      ‖g χ-p χ‖ ≤ A*(‖g χ‖+C*Real.log ((N:ℝ)*(|t|+2)))+(16+10*eulerSize N) := by
    have h := htr hn hg χ hχ hX hσ ((div_le_one hl).mpr hLc) t
    rw [show ∀ x y : ℂ, -x-y = -(x+y) from fun _ _ => by ring,norm_neg] at h
    have h' : ‖g χ-p χ‖ ≤ perronZeroCoefficient X (c/L)*
        (‖g χ‖+C*Real.log ((N:ℝ)*(|t|+2)))+(16+10*eulerSize N) := by
      simpa only [g,p,longSample,X,s,L,sub_neg_eq_add,add_assoc] using h
    exact h'.trans (add_le_add
      (mul_le_mul_of_nonneg_right ha (add_nonneg (norm_nonneg (g χ)) hH)) le_rfl)
  have hdiff := oddSample_error_of_anchor he hn g p g hA.le hH (by positivity) herr
  have hheight' := mul_le_mul_of_nonneg_left (hheight t ht) hC.le
  change C*Real.log ((N:ℝ)*(|t|+2)) ≤ C*(2*L) at hheight'
  have hhead : ‖oddSample g‖+C*Real.log ((N:ℝ)*(|t|+2)) ≤ (F+2*C)*L := by
    linarith only [hgb,hheight']
  have htri : ‖oddSample p‖ ≤ ‖oddSample g-oddSample p‖ + ‖oddSample g‖ := by
    rw [norm_sub_rev]
    simpa only [sub_add_cancel] using norm_add_le (oddSample p-oddSample g) (oddSample g)
  change eulerSize N ≤ 1*L at hEuler
  change ‖oddSample p‖ ≤ (F+A*(F+2*C)+26)*L
  linarith only [hdiff,htri,hgb,hEuler,hL1,mul_le_mul_of_nonneg_left hhead hA.le]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_longColumn_norm_fixed

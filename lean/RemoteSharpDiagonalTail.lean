import RemoteShortDeficit
import RemoteDiagonalTailMass

noncomputable section
open MeasureTheory Filter Set ConditionalGoldbach LiLiuRemotePole LiLiuRemoteMoment
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Coprime prime-power diagonal mass retained by a sharp logarithmic cutoff. -/
def sharpDiagonalHead (N : ℕ) (u D : ℝ) : ℝ :=
  (∑' n : ℕ, if Real.log n/Real.log N < D then shortWeight N u n else 0)/(Real.log N)^2

def sharpDiagonalTail (N : ℕ) (u D : ℝ) : ℝ :=
  (∑' n : ℕ, if D ≤ Real.log n/Real.log N then shortWeight N u n else 0)/(Real.log N)^2

private theorem sharp_head_integral (N : ℕ) {u D : ℝ} (hD : 0<D) :
    (∫ z in Ioi (expCoordinate D), tiltWeight (u:ℂ) z ∂primeMeasure N) =
      (sharpDiagonalHead N u D:ℂ) := by
  rw [←integral_indicator measurableSet_Ioi,primeMeasure,integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp only [sharpDiagonalHead,←tsum_div_const,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  let t := Real.log n/Real.log N
  have ht : 0≤t := div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have he : atom N n ∈ Ioi (expCoordinate D) ↔ t<D := by
    change Real.exp (-max D 0) < Real.exp (-max t 0) ↔ _
    rw [max_eq_left hD.le,max_eq_left ht,Real.exp_lt_exp,neg_lt_neg_iff]
  rw [ENNReal.toReal_ofReal (atomMass_nonneg N n)]
  by_cases h : t<D
  · rw [indicator_of_mem (he.mpr h),ite_eq_left h]
    change atomMass N n • tiltWeight (u:ℂ) (expCoordinate t) = _
    rw [tiltWeight_expCoordinate _ ht,Complex.real_smul,atomMass]
    by_cases hcop : n.Coprime N
    · rw [show -((u:ℂ)-1)*(t:ℂ)=((-(u-1)*t:ℝ):ℂ) by push_cast; ring,←Complex.ofReal_exp]
      simp only [shortWeight,ite_eq_left hcop]
      change (((mangoldt n)^2/n*Real.exp (-1*t)/(Real.log N)^2:ℝ):ℂ) * _ =
        (((mangoldt n)^2/n*Real.exp (-u*t)/(Real.log N)^2:ℝ):ℂ)
      rw [←Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      calc
        _ = (mangoldt n)^2/n/(Real.log N)^2 * (Real.exp (-1*t)*Real.exp (-(u-1)*t)) := by ring
        _ = _ := by rw [←Real.exp_add,show -1*t+ -(u-1)*t= -u*t by ring]; ring
    · simp [shortWeight,hcop]
  · change ¬Real.log n/Real.log N<D at h
    simp [indicator_of_notMem (fun hm => h (he.mp hm)),h]

/-- The missing sharp diagonal has a nonvanishing limit on its natural L²
scale for each fixed positive cutoff exponent. -/
theorem sharp_diagonal_tail_limit {u D : ℝ} (hu : 1<u) (hD : 0<D) :
    Tendsto (fun N : ℕ => sharpDiagonalTail N u D) atTop
      (𝓝 (Real.exp (-u*D)*(D/u+1/u^2))) := by
  have hu' : 1<(u:ℂ).re := hu
  have hu0 : 0<u := zero_lt_one.trans hu
  let f : C(UnitSegment, ℂ) := ⟨tiltWeight (u:ℂ),continuous_tiltWeight hu'⟩
  have h := LiLiuRemoteMoments.setIntegral_tendsto_complex prime_measure_tendsto
    measurableSet_Ioi (model_frontier_cut D hD) f
  change Tendsto (fun N => ∫ z in Ioi (expCoordinate D), tiltWeight (u:ℂ) z ∂primeMeasure N)
    atTop (𝓝 (∫ z in Ioi (expCoordinate D), tiltWeight (u:ℂ) z ∂modelMeasure)) at h
  rw [integral_tiltWeight_model_Ioi hu' hD,←intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_moment (u:=(u:ℂ)) hu0) hD.le,integral_moment_Ioi_zero hu0,integral_moment_Ioi hu0 hD.le] at h
  simp_rw [sharp_head_integral _ hD] at h
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  have hhead : Tendsto (fun N => sharpDiagonalHead N u D) atTop
      (𝓝 (1/u^2 - Real.exp (-u*D)*(D/u+1/u^2))) := by
    simpa only [Function.comp_def,←Complex.ofReal_one,←Complex.ofReal_pow,←Complex.ofReal_div,
      ←Complex.ofReal_neg,←Complex.ofReal_mul,←Complex.ofReal_exp,←Complex.ofReal_add,
      ←Complex.ofReal_sub,Complex.ofReal_re] using hr
  have hsub := (shortWeight_normalized_tendsto hu0).sub hhead
  rw [sub_sub_cancel] at hsub
  apply hsub.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hn
  let head (n : ℕ) := if Real.log n/Real.log N < D then shortWeight N u n else 0
  have htot := shortWeight_summable hn hu0
  have hhead' : Summable head := htot.of_nonneg_of_le
    (fun n => by dsimp [head]; split <;> simp [shortWeight_nonneg])
    (fun n => by dsimp [head]; split <;> simp [shortWeight_nonneg])
  dsimp only [sharpDiagonalHead,sharpDiagonalTail,Pi.sub_apply]
  rw [←sub_div,←htot.tsum_sub hhead']
  congr 1
  apply tsum_congr
  intro n
  by_cases hh : Real.log n / Real.log N < D <;> simp [head,hh,not_le.mpr,le_of_not_gt]

/-- The full Selberg smoothing loss dominates the entire sharp tail. -/
theorem sharp_tail_le_smoothing_loss {N : ℕ} (hn : 2≤N) {c D : ℝ} (hc : 0<c) (hD : 0<D) :
    sharpDiagonalTail N (2*c) D ≤
      (∑' j : ℕ, diagonalTailTerm N (Real.exp (D*Real.log N)) (c/Real.log N) j)/(Real.log N)^2 := by
  let L := Real.log N
  let X := Real.exp (D*L)
  let σ := c/L
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos hD hL)
  let w (n : ℕ) := if D≤Real.log n/L then shortWeight N (2*c) n else 0
  have hw : Summable w := (shortWeight_summable hn (mul_pos (by norm_num : (0:ℝ)<2) hc)).of_nonneg_of_le
    (fun n => by dsimp [w]; split <;> simp [shortWeight_nonneg])
    (fun n => by dsimp [w]; split <;> simp [shortWeight_nonneg])
  have hzero : w 0=0 := by simp [w,shortWeight,mangoldt]
  unfold sharpDiagonalTail
  change (∑' n,w n)/L^2 ≤ (∑' j,diagonalTailTerm N X σ j)/L^2
  rw [hw.tsum_eq_zero_add,hzero,zero_add]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 1).2 hw)
    (diagonalTailTerm_summable N hX (div_pos hc hL))
  intro j
  let n := j+1
  have hnp : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  by_cases hj : D≤Real.log n/L
  · have hXn : X≤(n:ℝ) := by
      rw [←Real.exp_log hnp]
      exact Real.exp_le_exp.mpr ((le_div_iff₀ hL).mp hj)
    have hx := smoothedPerronWeight_eq_zero_of_le hX n hXn
    change w n ≤ _
    unfold diagonalTailTerm diagonalCoefficient
    change w n ≤ (if n.Coprime N then (mangoldt n)^2/n else 0)*(n:ℝ)^(-2*σ)*
      (1-(smoothedPerronWeight X n)^2)
    rw [hx]
    simp only [w,hj,ite_true,shortWeight,zero_pow (by decide : 2≠0),sub_zero,mul_one]
    rw [Real.rpow_def_of_pos hnp]
    have he : -(2*c)*(Real.log n/L)=Real.log n*(-2*σ) := by dsimp [σ]; ring
    change (if n.Coprime N then (mangoldt n)^2/n*Real.exp (-(2*c)*(Real.log n/L)) else 0) ≤
      (if n.Coprime N then (mangoldt n)^2/n else 0)*Real.exp (Real.log n*(-2*σ))
    rw [he]
    split <;> simp_all only [zero_mul,le_refl]
  · exact (show w n=0 from ite_eq_right hj).le.trans (diagonalTailTerm_nonneg N hX σ j)

theorem eventually_smoothing_loss_lower {c D η : ℝ} (hc : 1<2*c) (hD : 0<D)
    (hη : η < Real.exp (-(2*c)*D)*(D/(2*c)+1/(2*c)^2)) :
    ∀ᶠ N : ℕ in atTop, η*(Real.log N)^2 ≤
      ∑' j : ℕ, diagonalTailTerm N (Real.exp (D*Real.log N)) (c/Real.log N) j := by
  filter_upwards [(sharp_diagonal_tail_limit hc hD).eventually (Ioi_mem_nhds hη),eventually_ge_atTop (2:ℕ)]
    with N htail hn
  exact (le_div_iff₀ (sq_pos_of_pos (Real.log_pos (by exact_mod_cast hn : 1<(N:ℝ))))).mp
    ((le_of_lt htail).trans (sharp_tail_le_smoothing_loss hn (by linarith) hD))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sharp_diagonal_tail_limit
#print axioms LiLiuRemoteSelberg.sharp_tail_le_smoothing_loss
#print axioms LiLiuRemoteSelberg.eventually_smoothing_loss_lower

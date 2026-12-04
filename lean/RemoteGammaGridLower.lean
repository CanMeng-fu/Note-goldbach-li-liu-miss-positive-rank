import ConditionalGoldbach.Proofs.BetaIdentity
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open ConditionalGoldbach Complex Filter
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem real_gamma_shift {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (hd' : d < 1) :
    Real.Gamma (x+d) ≤ Real.Gamma x * x^d := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx
    (show 0 < x+1 by linarith) (sub_pos.mpr hd') hd (show 1-d+d=1 by ring)
  rw [show (1-d)*x+d*(x+1)=x+d by ring,Real.Gamma_add_one hx.ne',
    Real.mul_rpow hx.le (Real.Gamma_pos_of_pos hx).le] at h
  calc
    _ ≤ _ := h
    _ = (Real.Gamma x^(1-d)*Real.Gamma x^d)*x^d := by ring
    _ = _ := by rw [← Real.rpow_add (Real.Gamma_pos_of_pos hx)]; simp

private def gammaRatio (z : ℂ) (d : ℝ) : ℝ := ‖Gamma (z+d)‖ / ‖Gamma z‖

private theorem gammaRatio_step {z : ℂ} {d : ℝ} (hz : 0 < z.re) (hd : 0 < d) :
    gammaRatio z d ≤ gammaRatio (z+1) d := by
  have hzd : 0 < (z+(d:ℂ)).re := by simp; linarith
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hn' : z+(d:ℂ) ≠ 0 := by intro h; simp [h] at hzd
  have hnle : ‖z‖ ≤ ‖z+(d:ℂ)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,ofReal_re,ofReal_im,add_zero]
    nlinarith [mul_pos hz hd, sq_nonneg d]
  unfold gammaRatio
  rw [show z+1+(d:ℂ)=z+d+1 by ring,Complex.Gamma_add_one _ hn',
    Complex.Gamma_add_one _ hn,norm_mul,norm_mul,mul_div_mul_comm]
  exact le_mul_of_one_le_left (by positivity) ((one_le_div (norm_pos_iff.mpr hn)).mpr hnle)

private theorem gammaRatio_nat (z : ℂ) {d : ℝ} (hz : 0 < z.re) (hd : 0 < d) (m : ℕ) :
    gammaRatio z d ≤ gammaRatio (z+m) d := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [Nat.cast_succ, ← add_assoc] using
      ih.trans (gammaRatio_step (show 0 < (z+(m:ℂ)).re by simp; positivity) hd)

private theorem gammaRatio_cone {z : ℂ} {d : ℝ} (hz : 0 < z.re) (hd : 0 < d) (hd' : d < 1)
    (hcone : ‖z‖ ≤ 2*z.re) : gammaRatio z d ≤ 2*z.re^d := by
  let x := z.re
  have hx : 0 < x := hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hd1 := sub_pos.mpr hd'
  have hΓx := Real.Gamma_pos_of_pos hx
  have hΓd := Real.Gamma_pos_of_pos hd1
  have hΓz : 0 < ‖Gamma z‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz)
  have h := norm_betaIntegral_le_real (z+(d:ℂ)) ((1-d:ℝ):ℂ)
  have hz' : 0 < (z+(d:ℂ)).re := by simp; linarith
  change ‖betaIntegral (z+(d:ℂ)) ((1-d:ℝ):ℂ)‖ ≤
    (betaIntegral ((x+d:ℝ):ℂ) ((1-d:ℝ):ℂ)).re at h
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hz' hd1,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using add_pos hx hd) hd1,
    show z+(d:ℂ)+((1-d:ℝ):ℂ) = z+1 by push_cast; ring,
    ← Complex.ofReal_add,show x+d+(1-d)=x+1 by ring,
    Complex.Gamma_add_one _ hz0] at h
  simp only [Complex.Gamma_ofReal,← Complex.ofReal_mul,← Complex.ofReal_div,
    Complex.ofReal_re,Real.Gamma_add_one hx.ne',norm_div,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hΓd.le] at h
  have hh := (div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hz0) hΓz) (mul_pos hx hΓx)).mp h
  have hc : ‖Gamma (z+(d:ℂ))‖*(x*Real.Gamma x) ≤ Real.Gamma (x+d)*(‖z‖*‖Gamma z‖) := by
    apply (mul_le_mul_iff_of_pos_right hΓd).mp
    linarith only [hh]
  have hb := mul_le_mul (real_gamma_shift hx hd hd') (mul_le_mul_of_nonneg_right hcone hΓz.le)
    (mul_nonneg (norm_nonneg _) hΓz.le) (mul_nonneg hΓx.le (Real.rpow_nonneg hx.le _))
  apply (div_le_iff₀ hΓz).mpr
  apply (mul_le_mul_iff_of_pos_right (mul_pos hx hΓx)).mp
  change _ ≤ 2*x^d*‖Gamma z‖*(x*Real.Gamma x)
  dsimp only [x] at hc hb ⊢
  linarith only [hc,hb]

/-- Uniform lower bound for the frozen gamma quotient on a grid whose heights
grow at most logarithmically with the conductor. -/
theorem eventually_gammaQuotient_norm_lower {c K : ℝ} (hc : 0 < c) (_hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ K*Real.log N →
      (1/4 : ℝ) ≤ ‖gammaQuotient (line (c/Real.log N) t)‖ := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim : Tendsto (fun N : ℕ => (2*c)*(Real.log (Real.log N)/Real.log N)) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul (2*c)
  filter_upwards [hL.eventually_ge_atTop (max (c+1) (max (K+2) 2)),
    hlim.eventually_lt_const (Real.log_pos (by norm_num : (1:ℝ) < 2))] with N hL hlog
  intro t ht
  let L := Real.log N
  let d := c/L
  have hcL : c+1 ≤ L := (le_max_left _ _).trans hL
  have hKL : K+2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL2 : 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLp : 0 < L := by linarith
  have hd : 0 < d := div_pos hc hLp
  have hd' : d < 1 := (div_lt_one hLp).mpr (by linarith)
  let z := line (3/4-d/2) (t/2)
  have hre : z.re = 3/4-d/2 := by simp [z,line]
  have him : z.im = t/2 := by simp [z,line]
  have hz : 0 < z.re := by rw [hre]; linarith
  have hzd : 0 < (z+(d:ℂ)).re := by simp; linarith
  let m := ⌈|t|⌉₊
  have hm : |t| ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < |t|+1 := Nat.ceil_lt_add_one (abs_nonneg t)
  have hr : (z+(m:ℂ)).re = z.re+m := by simp
  have hi : (z+(m:ℂ)).im = t/2 := by simp [him]
  have hx : 0 < (z+(m:ℂ)).re := by rw [hr]; positivity
  have hcone : ‖z+(m:ℂ)‖ ≤ 2*(z+(m:ℂ)).re := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_pos hx, hi, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), hr]
    linarith
  have hpow : (z+(m:ℂ)).re^d ≤ 2 := by
    have hxL : (z+(m:ℂ)).re ≤ L^2 := by
      rw [hr,hre]
      change |t| ≤ K*L at ht
      nlinarith only [ht, hm', hd, mul_nonneg (by linarith : 0 ≤ L-K-2) hLp.le, hL2]
    apply (Real.rpow_le_rpow hx.le hxL hd.le).trans
    rw [Real.rpow_def_of_pos (sq_pos_of_pos hLp), Real.log_pow, ← Real.exp_log (by norm_num : (0:ℝ)<2),
      Real.exp_le_exp]
    change 2*Real.log L*(c/L) ≤ Real.log 2
    change 2*c*(Real.log L/L) < Real.log 2 at hlog
    calc
      _ = 2*c*(Real.log L/L) := by ring
      _ ≤ _ := hlog.le
  have hen := (gammaRatio_nat z hz hd m).trans (gammaRatio_cone hx hd hd' hcone)
  have hGamma : ‖Gamma (z+(d:ℂ))‖ ≤ 4*‖Gamma z‖ := by
    apply (div_le_iff₀ (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz))).mp
    exact hen.trans (by linarith only [hpow])
  have hnum : (3/2-line d t)/2 = conj z := by
    dsimp only [z,line]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  have hden : (3/2+line d t)/2 = z+(d:ℂ) := by
    dsimp only [z,line]
    push_cast
    ring
  change _ ≤ ‖gammaQuotient (line d t)‖
  rw [gammaQuotient,hnum,hden,norm_div,Complex.Gamma_conj,norm_conj]
  apply (le_div_iff₀ (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hzd))).mpr
  linarith only [hGamma]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_gammaQuotient_norm_lower

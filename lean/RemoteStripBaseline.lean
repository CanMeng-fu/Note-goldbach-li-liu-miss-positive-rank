import RemoteStripProduct
import RemoteBadProduct
import RemoteConductorScale
import RemoteStripPower
import ConditionalGoldbach.Proofs.PoleModel

noncomputable section
open Complex Filter Set ConditionalGoldbach LiLiuRemoteConductor LiLiuRemoteBaseline
open scoped Topology ComplexConjugate
namespace LiLiuRemotePole

abbrev evenAtTop : Filter ℕ := atTop ⊓ 𝓟 {N | Even N}

private lemma exp_sub_one_limit {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun N => Real.exp (f N)-1) atTop (𝓝 0) := by
  simpa using (Real.continuous_exp.continuousAt.tendsto.comp h).sub_const 1

private lemma strip_bad_ratio (u : ℂ) (hu : 0 < u.re) :
    Tendsto (fun N => badRatio N (stripWidth N u)) atTop (𝓝 1) := by
  have h := primeFactors_log_inv_sub_one_isLittleO.tendsto_div_nhds_zero
  have ht : Tendsto (fun N => 2*‖stripWidth N u‖ *
      ∑ p ∈ N.primeFactors, Real.log p/((p:ℝ)-1)) atTop (𝓝 0) := by
    have hlim := h.const_mul (2*‖u‖)
    rw [mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [norm_stripWidth hN,mul_one_div]
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) _ (exp_sub_one_limit ht)
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact norm_badRatio_sub_one_le N (stripWidth_re_pos hN hu).le

private lemma strip_good_ratio (u : ℂ) (hu : 0 < u.re) :
    Tendsto (fun N => goodRatio N (stripWidth N u)) atTop (𝓝 1) := by
  have ht : Tendsto (fun N => goodRatioConstant*‖stripWidth N u‖^2) atTop (𝓝 0) := by
    simpa using ((stripWidth_tendsto u).norm.pow 2).const_mul goodRatioConstant
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) _ (exp_sub_one_limit ht)
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact good_product_bound N _ (fun p hp =>
    norm_one_sub_natCast_cpow_neg_le (by omega : 0 < p) (stripWidth_re_pos hN hu).le)

private lemma product_factorized (N : ℕ) (he : Even N) (hn : 0 < N) {w : ℂ} (hw : 0 ≤ w.re) :
    (singularSeries N:ℂ)*baselineProductR N w = badRatio N w*goodRatio N w := by
  have eq (z : ℂ) : baselineProductR N z =
      (∏ p ∈ N.primeFactors, (1-(p:ℂ)^(-1-z)))*(∏' p, (1+baselineEulerTerm N p z)) := by
    unfold baselineProductR
    congr 1
    exact (tprod_congr (fun p => baselineEulerTerm_eq N p z)).symm
  have hzero := baselineProductR_zero N he hn
  rw [eq] at hzero
  rw [eq,finite_bad_product_eq,good_product_factor N w
    (fun p hp => norm_one_sub_natCast_cpow_neg_le (by omega : 0 < p) hw)]
  linear_combination badRatio N w*goodRatio N w*hzero

theorem strip_normalized_baseline (u : ℂ) (hu : 0 < u.re) :
    Tendsto (fun N => (singularSeries N:ℂ)*baselineProductR N (stripWidth N u))
      evenAtTop (𝓝 1) := by
  have h := ((strip_bad_ratio u hu).mul (strip_good_ratio u hu)).mono_left
    (show evenAtTop ≤ atTop from inf_le_left)
  rw [one_mul] at h
  apply h.congr'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 2] with N hn he
  exact (product_factorized N he (by omega) (stripWidth_re_pos hn hu).le).symm

end LiLiuRemotePole

#print axioms LiLiuRemotePole.strip_normalized_baseline

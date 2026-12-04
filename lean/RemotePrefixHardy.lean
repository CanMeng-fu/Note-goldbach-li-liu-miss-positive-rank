import RemotePrefixShell

noncomputable section
open Finset MeasureTheory Set ConditionalGoldbach
namespace LiLiuRemotePrefix

/-- Upper bound for the true Hardy norm on any compact interval inside (0,1).
The derivative integral is restricted to the very same interval. -/
theorem interval_norm_upper {M : ℕ} (hM : 0<M) {a l r : ℝ} (ha : 0≤a)
    (hl : 0<l) (hlr : l≤r) (hr : r≤1) {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f)
    (hs : tsupport f ⊆ Set.Icc l r) (hz : f l=0) :
    (2*Real.pi)*normFunctional M f a ≤ 3*(M:ℝ)^(2*a)*(∫ u in l..r,deriv f u^2) := by
  let P (u : ℝ) := (f u/2-u*deriv f u)^2
  let G (u : ℝ) := (((M:ℝ)*u)^(2*a)/(1+((M:ℝ)*u)^(-2*(beta-a))))*P u
  let C := (M:ℝ)^(2*a)
  have hc : 0≤C := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hMp : 0<(M:ℝ) := by exact_mod_cast hM
  have heq : (2*Real.pi)*normFunctional M f a = ∫ u in Set.Icc l r,G u := by
    unfold normFunctional
    rw [←mul_assoc,mul_inv_cancel₀ (by positivity : 2*Real.pi≠0),one_mul]
    have hh : (∫ u in Set.Ioi (0:ℝ),G u) = ∫ u in Set.Icc l r,G u :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ h => hl.trans_le h.1) (by
        intro u hu
        have h := fun h => hu.2 (hs h)
        simp [G,P,image_eq_zero_of_notMem_tsupport h,deriv_of_notMem_tsupport h])
    rw [←hh]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu' : 0<u := hu
    dsimp only
    rw [LiLiuMirrorRieszBridge.derivativeWeight_formula hu' (hf.differentiable (by decide) u),mul_pow,Real.sq_sqrt hu'.le]
    dsimp only [G,P]
    have alg (x b q : ℝ) : x*(u*q)/b/u=x/b*q := by
      by_cases hb : b=0
      · simp [hb]
      · field_simp [hu'.ne',hb]
    exact alg _ _ _
  have bound (u : ℝ) (hu : u∈Set.Icc l r) :
      ‖G u‖≤C*(f u^2+2*deriv f u^2) := by
    have hup := hu.2.trans hr
    have hpos := hl.trans_le hu.1
    have hnum := Real.rpow_le_rpow (mul_nonneg hMp.le hpos.le) (mul_le_of_le_one_right hMp.le hup) (show 0≤2*a by linarith)
    have hd := Real.rpow_pos_of_pos (mul_pos hMp hpos) (-2*(beta-a))
    have hn := Real.rpow_nonneg (mul_nonneg hMp.le hpos.le) (2*a)
    have hratio := (div_le_self hn (by linarith only [hd] : 1≤1+((M:ℝ)*u)^(-2*(beta-a)))).trans hnum
    have hsq : u^2≤1 := by simpa using pow_le_pow_left₀ hpos.le hup 2
    have he : P u≤f u^2+2*deriv f u^2 := by
      dsimp [P]
      nlinarith only [sq_nonneg (f u/2+u*deriv f u),sq_nonneg (f u),mul_le_mul_of_nonneg_right hsq (sq_nonneg (deriv f u))]
    have hg : 0≤G u := mul_nonneg (div_nonneg hn (by linarith)) (sq_nonneg _)
    rw [Real.norm_of_nonneg hg]
    exact mul_le_mul hratio he (sq_nonneg _) hc
  have hdf := hf.continuous_deriv le_rfl
  have hmaj : Continuous (fun u => C*(f u^2+2*deriv f u^2)) :=
    continuous_const.mul ((hf.continuous.pow 2).add (continuous_const.mul (hdf.pow 2)))
  have hi : IntegrableOn (fun u => C*(f u^2+2*deriv f u^2)) (Set.Icc l r) volume := hmaj.continuousOn.integrableOn_Icc
  have hb : ∀ᵐ u ∂volume.restrict (Set.Icc l r), ‖G u‖≤C*(f u^2+2*deriv f u^2) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall bound)
  have hh := MeasureTheory.norm_integral_le_of_norm_le (f:=G) hi hb
  have hineq := (le_abs_self _).trans hh
  rw [heq]
  apply hineq.trans
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f:=fun u => f u^2) (g:=fun u => 2*deriv f u^2)
      ((hf.continuous.pow 2).intervalIntegrable _ _) ((continuous_const.mul (hdf.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hm := LiLiuPositiveRank.grid_mass_le hf l (r-l) (sub_nonneg.mpr hlr) 1 (fun i hi => by
    have : i=0 := by omega
    simpa [this] using hz)
  simp only [Nat.cast_one,one_mul,add_sub_cancel] at hm
  change C*((∫ u in l..r,f u^2)+2*(∫ u in l..r,deriv f u^2))≤3*C*(∫ u in l..r,deriv f u^2)
  have h1 : (r-l)^2≤1 := by
    simpa using pow_le_pow_left₀ (sub_nonneg.mpr hlr) (by linarith : r-l≤1) 2
  have hn : 0≤∫ u in l..r,deriv f u^2 := intervalIntegral.integral_nonneg hlr (fun _ _ => sq_nonneg _)
  have hm' := hm.trans ((mul_le_mul_of_nonneg_right h1 hn).trans_eq (one_mul _))
  nlinarith only [mul_le_mul_of_nonneg_left hm' hc]

/-- Hardy cost for the actual test realizing the cumulative-weight variance. -/
theorem shellTest_norm_upper {M A m : ℕ} (ha : 0 < A) (hend : A+m<M) (w : ℕ→ℝ)
    (a : ℝ) (hparam : 0≤a) :
    2*Real.pi*normFunctional M (shellTest M A m w) a ≤
      3*(M:ℝ)^(2*a)*M*stepEnergy*variation m w := by
  have hM : 0<M := by omega
  have hMr : 0<(M:ℝ) := by exact_mod_cast hM
  let wf := shellTest_allowed ha hend w
  have hzero : shellTest M A m w ((A:ℝ)/M)=0 := by
    simp only [shellTest,mul_div_cancel₀ _ hMr.ne',sub_self]
    simpa using (smoothNodes_node (optimalNode m w) (optimal_nodes m w).1 (Nat.zero_le m)).trans (optimal_nodes m w).1
  have hb := interval_norm_upper hM hparam (by positivity : 0<(A:ℝ)/M)
    (show (A:ℝ)/M≤((A:ℝ)+m)/M by gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
    (show ((A:ℝ)+m)/M≤1 from (div_le_one hMr).mpr (by exact_mod_cast hend.le))
    (wf.smooth.of_le (by decide)) (active_interval hM w) hzero
  rw [shellTest_derivative hM A m w] at hb
  exact hb.trans_eq (by ring)

/-- Variance times the true Hardy norm squared is controlled by the square
of the attained residue pairing, without dividing by a possibly zero norm. -/
theorem normalized_shell_pairing {N M A m : ℕ} [NeZero N] (hA : 0<A) (hwin : A+m<M)
    (b : ZMod N→ℝ) (a : ℝ) (ha : 0≤a) :
    let w := shellWeight N A b
    let g := shellTest M A m w
    2*Real.pi*normFunctional M g a*variation m w ≤
      3*(M:ℝ)^(2*a)*(M:ℝ)^2*stepEnergy*(∑ i : ZMod N,LiLiuResidueSquares.residueSample N M g i*b i)^2 := by
  intro w g
  have hM : 0<M := by omega
  have hp : 0<(M:ℝ) := by exact_mod_cast hM
  have hz : 0≤variation m w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm := mul_le_mul_of_nonneg_right (shellTest_norm_upper hA hwin w a ha) hz
  rw [show (∑ i : ZMod N,LiLiuResidueSquares.residueSample N M g i*b i)=_ from shellTest_samples hM hwin.le b,
    div_pow,Real.sq_sqrt hp.le]
  apply hnorm.trans_eq
  field_simp [hp.ne']
  ring

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.interval_norm_upper
#print axioms LiLiuRemotePrefix.shellTest_norm_upper
#print axioms LiLiuRemotePrefix.normalized_shell_pairing

import RemoteModelCurvature

noncomputable section
open MeasureTheory ConditionalGoldbach Finset Set
open scoped Interval
namespace LiLiuRemoteModel

private theorem convolution_end {f : ℝ→ℝ} (hf : FiniteModelWeight f) {y : ℝ} (hy : 2 ≤ y) :
    signedConvolution f y=0 := by
  by_contra hn
  have h := (FiniteModel.signedConvolution_support f hf hn).2
  linarith [hf.upper_lt_one]

private theorem convolution_origin {f : ℝ→ℝ} (hf : FiniteModelWeight f) :
    signedConvolution f 0 = 2*(∫ u : ℝ,f u^2) := by
  have hz : sumConvolution f 0=0 := by
    by_contra h
    have := (FiniteModel.sumConvolution_support f hf h).1
    linarith [hf.lower_pos]
  rw [signedConvolution,hz,sub_zero,FiniteModel.differenceConvolution_eq_real_integral f hf]
  simp [pow_two]

/-- A finite lattice rule at an arbitrary real mesh. The endpoint may be
as far as one mesh step beyond the support. -/
theorem short_lattice {f : ℝ→ℝ} (hf : FiniteModelWeight f) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 2) {n : ℕ} (hn : 0 < n) (hend : 2 ≤ (n:ℝ)*h) (hlen : (n:ℝ)*h ≤ 2+h) :
    |(∫ u : ℝ,f u^2)+∑ j∈range (n-1),signedConvolution f (((j:ℝ)+1)*h)| ≤
      h*(∫ u : ℝ,deriv f u^2) := by
  let C := signedConvolution f
  let b := (n:ℝ)*h
  let E := ∫ u : ℝ,deriv f u^2
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hb : 0 < b := mul_pos hnR hh
  have hbound : b ≤ 4 := by dsimp [b]; linarith
  have hzero : C b=0 := convolution_end hf hend
  have hint : (∫ u in (0:ℝ)..b,C u)=0 := by
    rw [intervalIntegral.integral_of_le hb.le]
    calc
      _ = ∫ u in Set.Ioi (0:ℝ), C u := by
        symm
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (s:=Set.Ioc 0 b)
          (fun _ h => h.1)
        intro y hy
        have hab : b<y := lt_of_not_ge fun h => hy.2 ⟨hy.1,h⟩
        exact convolution_end hf (hend.trans hab.le)
      _ = 0 := FiniteModel.signedConvolution_integral_zero f hf

  have smooth : ContDiff ℝ 2 C := (FiniteModel.signedConvolution_contDiff f hf).of_le (by norm_num)
  have hcurv (x : ℝ) : |iteratedDerivWithin 2 C [[0,b]] x| ≤ 3*E := by
    rw [uIcc_of_le hb.le]
    by_cases hx : x∈Set.Icc 0 b
    · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb) smooth.contDiffAt hx,iteratedDeriv_eq_iterate]
      exact signed_curvature hf x
    · rw [iteratedDerivWithin_succ,derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]),abs_zero]
      positivity
  have hquad := trapezoidal_error_le_of_c2 (a:=0) (b:=b) smooth.contDiffOn hcurv hn
  have hstep : (b-0)/(n:ℝ)=h := by dsimp [b]; rw [sub_zero,mul_div_cancel_left₀ _ hnR.ne']
  have hnode (j : ℕ) : 0+((j:ℝ)+1)*(b-0)/n=((j:ℝ)+1)*h := by
    rw [mul_div_assoc,hstep,zero_add]
  rw [trapezoidal_error,trapezoidal_integral,hint,sub_zero,hstep,hzero,add_zero] at hquad
  simp_rw [hnode] at hquad
  change |h*(signedConvolution f 0/2+_)|≤_ at hquad
  rw [convolution_origin hf,show 2*(∫ u : ℝ,f u^2)/2=(∫ u : ℝ,f u^2) by ring,abs_mul,abs_of_pos hh] at hquad
  apply (mul_le_mul_iff_right₀ hh).mp
  apply hquad.trans
  rw [sub_zero,abs_of_pos hb]
  apply (div_le_iff₀ (by positivity)).mpr
  change b^3*(3*E)≤h*(h*E)*(12*(n:ℝ)^2)
  have h := mul_le_mul_of_nonneg_right hbound (show 0 ≤ b^2*(3*E) by positivity)
  dsimp only [b] at h ⊢
  nlinarith only [h]

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.short_lattice

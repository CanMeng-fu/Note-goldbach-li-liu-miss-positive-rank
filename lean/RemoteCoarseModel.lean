import RemoteModelRows
import RemoteModelTail
import RemotePulseGridCost

noncomputable section
open Finset MeasureTheory ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy
namespace LiLiuRemoteModel

/-- Split the actual signed model at any integer divisor scale. The two
losses are the Dirichlet energy on the short rows and the mass on the long rows. -/
theorem model_two_scale_centered {N d Y : ℕ} (hN : 0<N) (hd : 0<d) (hY : 0<Y) (hYd : Y≤2*d)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f) :
    (continuousModel N d f).re+singularSeries N*(∑ q∈Icc 1 Y,coefficient N q)*(∫ u : ℝ,f u^2) ≤ singularSeries N*
      (4*(Y:ℝ)*((∫ u : ℝ,deriv f u^2)/d)+16/(Y:ℝ)*(6*(d:ℝ)*(∫ u : ℝ,f u^2))) := by
  let A := ∫ u : ℝ,f u^2
  let E := ∫ u : ℝ,deriv f u^2
  have hA : 0≤A := integral_nonneg fun _ => sq_nonneg _
  have hE : 0≤E := integral_nonneg fun _ => sq_nonneg _
  let R (q : ℕ) := coefficient N q*latticeRow d q f
  have hs : (∑ q∈Icc 1 Y,(R q+coefficient N q*A))≤4*(Y:ℝ)*(E/d) := by
    calc
      _ ≤ ∑ q∈Icc 1 Y,((q:ℝ)*coefficient N q)*(E/d) := by
        apply sum_le_sum
        intro q hq
        have h := (le_abs_self _).trans (lattice_row_error hd (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans hYd) hf)
        change A+latticeRow d q f≤((q:ℝ)/d)*E at h
        dsimp only [R]
        calc
          _ = coefficient N q*(A+latticeRow d q f) := by ring
          _ ≤ coefficient N q*(((q:ℝ)/d)*E) := mul_le_mul_of_nonneg_left h (coefficient_nonneg N q)
          _ = _ := by ring
      _ ≤ _ := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right (coefficient_prefix N Y) (div_nonneg hE (Nat.cast_nonneg _))
  have hl : (∑ q∈Ioc Y (2*d),R q)≤16/(Y:ℝ)*(6*(d:ℝ)*A) := by
    calc
      _ ≤ ∑ q∈Ioc Y (2*d),coefficient N q/(q:ℝ)*(6*(d:ℝ)*A) := by
        apply sum_le_sum
        intro q hq
        have h := lattice_row_mass (d:=d) (hY.trans (mem_Ioc.mp hq).1) hf
        exact (mul_le_mul_of_nonneg_left h (coefficient_nonneg N q)).trans_eq (by dsimp only [A]; ring)
      _ ≤ _ := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right (coefficient_tail N Y (2*d) hY) (by positivity)
  have hun : Icc 1 Y ∪ Ioc Y (2*d)=Icc 1 (2*d) := by
    ext q
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hdis : Disjoint (Icc 1 Y) (Ioc Y (2*d)) := disjoint_left.mpr fun _ h h' =>
    (not_lt_of_ge (mem_Icc.mp h).2) (mem_Ioc.mp h').1
  rw [model_divisor_rows hN]
  rw [mul_assoc (singularSeries N) (∑ q∈Icc 1 Y,coefficient N q),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (singularSeries_pos N).le
  change (∑ q∈Icc 1 (2*d),R q)+(∑ q∈Icc 1 Y,coefficient N q)*A≤_
  rw [←hun,sum_union hdis]
  rw [sum_add_distrib,←sum_mul] at hs
  linarith only [hs,hl]

theorem model_two_scale {N d Y : ℕ} (hN : 0<N) (hd : 0<d) (hY : 0<Y) (hYd : Y≤2*d)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f) :
    (continuousModel N d f).re ≤ singularSeries N*
      (4*(Y:ℝ)*((∫ u : ℝ,deriv f u^2)/d)+16/(Y:ℝ)*(6*(d:ℝ)*(∫ u : ℝ,f u^2))) := by
  have ha : 0≤∫ u : ℝ,f u^2 := integral_nonneg fun _ => sq_nonneg _
  have h := model_two_scale_centered hN hd hY hYd hf
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (singularSeries_pos N).le
    (sum_nonneg fun q _ => coefficient_nonneg N q)) ha)).trans h

/-- Both whole-line quadratic energies of a finite model weight are
supported on the unit interval. -/
theorem unit_energies {f : ℝ→ℝ} (hf : FiniteModelWeight f) :
    (∫ u in (0:ℝ)..1,f u^2)=(∫ u : ℝ,f u^2) ∧
    (∫ u in (0:ℝ)..1,deriv f u^2)=(∫ u : ℝ,deriv f u^2) := by
  have ht : tsupport f⊆Set.Icc (0:ℝ) 1 :=
    closure_minimal (fun u hu => ⟨(hf.mem_support_unit hu).1.le,(hf.mem_support_unit hu).2.le⟩) isClosed_Icc
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp only [←integral_Icc_eq_integral_Ioc]
  constructor
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [show f u=0 from by by_contra hn; exact hu (ht (subset_tsupport _ hn)),zero_pow (by decide : 2≠0)]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [deriv_of_notMem_tsupport (fun h => hu (ht h)),zero_pow (by decide : 2≠0)]

/-- A numerical upper cost for every allowed test with J nodal zeros,
uniform in the even modulus and independent of the dilation. -/
theorem coarse_model_centered {N d J : ℕ} (hN : 0<N) (hJ : 0<J) (hJd : J≤d)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f) (hz : ∀ j<J,f ((j:ℝ)/J)=0) :
    (continuousModel N d f).re+singularSeries N*(∑ q∈Icc 1 (d/J),coefficient N q)*(∫ u : ℝ,f u^2)
      ≤ (196*singularSeries N/(J:ℝ))*(∫ u in (0:ℝ)..1,deriv f u^2) := by
  let Y := d/J
  have hd := hJ.trans_le hJd
  have hY : 0<Y := Nat.div_pos hJd hJ
  have hYd : Y≤2*d := (Nat.div_le_self d J).trans (by omega)
  have h := model_two_scale_centered hN hd hY hYd hf
  obtain ⟨hm,he⟩ := unit_energies hf
  let A := ∫ u : ℝ,f u^2
  let E := ∫ u : ℝ,deriv f u^2
  have hA : 0≤A := integral_nonneg fun _ => sq_nonneg _
  have hE : 0≤E := integral_nonneg fun _ => sq_nonneg _
  have hmass := (LiLiuRemotePulseCost.midpoints_and_mass hJ (hf.smooth.of_le (by decide)) hz).2
  rw [hm,he] at hmass
  have hj : (0:ℝ)<J := Nat.cast_pos.mpr hJ
  have hy : (0:ℝ)<Y := Nat.cast_pos.mpr hY
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hsmall : (Y:ℝ)*J≤d := by exact_mod_cast Nat.div_mul_le_self d J
  have hlarge : (d:ℝ)≤2*((Y:ℝ)*J) := by
    have hlt : (d:ℝ)<(Y:ℝ)*J+J := by exact_mod_cast Nat.lt_div_mul_add (a:=d) hJ
    have h1 : (1:ℝ)≤Y := by exact_mod_cast hY
    nlinarith only [hlt,mul_le_mul_of_nonneg_right h1 hj.le]
  have hs : (Y:ℝ)*(E/d)≤E/J := by
    rw [←mul_div_assoc,div_le_div_iff₀ hd' hj]
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hE]
  have hl : (d:ℝ)*A/Y≤2*(E/J) := by
    apply (div_le_iff₀ hy).mpr
    apply (mul_le_mul_iff_left₀ hj).mp
    have hcancel : 2*(E/(J:ℝ))*Y*J=2*E*Y := by field_simp
    rw [hcancel]
    have hB : A*(J:ℝ)^2 ≤ E := (le_div_iff₀ (sq_pos_of_pos hj)).mp hmass
    nlinarith only [mul_le_mul_of_nonneg_right hlarge (mul_nonneg hA hj.le),
      mul_le_mul_of_nonneg_right hB hy.le]
  rw [he]
  apply h.trans
  calc
    _ ≤ singularSeries N*(196*(E/J)) := by
      apply mul_le_mul_of_nonneg_left _ (singularSeries_pos N).le
      change 4*(Y:ℝ)*(E/d)+16/(Y:ℝ)*(6*(d:ℝ)*A)≤_
      calc
        _ = 4*((Y:ℝ)*(E/d))+96*((d:ℝ)*A/Y) := by ring
        _ ≤ 4*(E/J)+96*(2*(E/J)) := add_le_add
          (mul_le_mul_of_nonneg_left hs (by norm_num)) (mul_le_mul_of_nonneg_left hl (by norm_num))
        _ = _ := by ring
    _ = _ := by dsimp [E]; ring

theorem coarse_model_upper {N d J : ℕ} (hN : 0<N) (hJ : 0<J) (hJd : J≤d)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f) (hz : ∀ j<J,f ((j:ℝ)/J)=0) :
    (continuousModel N d f).re≤(196*singularSeries N/(J:ℝ))*(∫ u in (0:ℝ)..1,deriv f u^2) := by
  have ha : 0≤∫ u : ℝ,f u^2 := integral_nonneg fun _ => sq_nonneg _
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (singularSeries_pos N).le
    (sum_nonneg fun q _ => coefficient_nonneg N q)) ha)).trans (coarse_model_centered hN hJ hJd hf hz)

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.model_two_scale
#print axioms LiLiuRemoteModel.model_two_scale_centered
#print axioms LiLiuRemoteModel.coarse_model_upper
#print axioms LiLiuRemoteModel.coarse_model_centered

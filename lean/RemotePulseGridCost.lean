import LiLiuCentralGrid
import MirrorRieszBridge

noncomputable section
open Finset MeasureTheory Set ConditionalGoldbach
namespace LiLiuRemotePulseCost

/-- On an even grid, the odd samples and the continuous mass are both
bounded by the energy needed to interpolate the intervening zeros. -/
theorem midpoints_and_mass {H : ℕ} (hH : 0<H) {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f)
    (hz : ∀ j<H,f ((j:ℝ)/H)=0) :
    let A := ∫ x in (0:ℝ)..1,deriv f x^2
    (∑ j∈range H,f (((j:ℝ)+1/2)/H)^2) ≤ A/H ∧
      (∫ x in (0:ℝ)..1,f x^2) ≤ A/(H:ℝ)^2 := by
  let a (j : ℕ) := (j:ℝ)/H
  let b (j : ℕ) := ((j:ℝ)+1/2)/H
  let E (j : ℕ) := ∫ x in a j..a (j+1),deriv f x^2
  have hp : 0<(H:ℝ) := by exact_mod_cast hH
  have hs (j : ℕ) : a (j+1)-a j=(H:ℝ)⁻¹ := by simp [a,add_div,one_div]
  have hab (j : ℕ) : a j≤a (j+1) := by linarith only [hs j,inv_pos.mpr hp]
  have hc := (hf.continuous_deriv le_rfl).pow 2
  have hsumE := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=a) (n:=H) (fun j _ => hc.intervalIntegrable (a j) (a (j+1)))
  have hsumF := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=a) (n:=H) (fun j _ => (hf.continuous.pow 2).intervalIntegrable (a j) (a (j+1)))
  have ha : a 0=0 := by simp [a]
  have hb : a H=1 := div_self hp.ne'
  rw [ha,hb] at hsumE hsumF
  simp only [Pi.pow_apply] at hsumE hsumF
  have hpt (j : ℕ) (hj : j<H) (x : ℝ) (hx : x∈Icc (a j) (a (j+1))) :
      f x^2≤(H:ℝ)⁻¹*E j := by
    simpa [E,hs] using LiLiuPositiveRank.point_sq_le_cell hf hx (hz j hj)
  constructor
  · calc
      _ ≤ ∑ j∈range H,(H:ℝ)⁻¹*E j := by
        refine sum_le_sum fun j hj => hpt j (mem_range.mp hj) _ ⟨?_,?_⟩
        · apply div_le_div_of_nonneg_right _ hp.le; linarith
        · dsimp [a]; push_cast; apply div_le_div_of_nonneg_right _ hp.le; linarith
      _ = _ := by rw [←mul_sum,show (∑ j∈range H,E j)=_ from hsumE]; ring
  · have hcell (j : ℕ) (hj : j<H) : (∫ x in a j..a (j+1),f x^2) ≤ (H:ℝ)⁻¹^2*E j := by
      have h := intervalIntegral.integral_mono_on (μ:=volume) (hab j)
        ((hf.continuous.pow 2).intervalIntegrable ..) (continuous_const.intervalIntegrable ..) (hpt j hj)
      rw [intervalIntegral.integral_const,smul_eq_mul,hs] at h
      simp only [Pi.pow_apply] at h
      nlinarith only [h]
    rw [←hsumF]
    calc
      _ ≤ ∑ j∈range H,(H:ℝ)⁻¹^2*E j := sum_le_sum fun j hj => hcell j (mem_range.mp hj)
      _ = _ := by rw [←mul_sum,show (∑ j∈range H,E j)=_ from hsumE]; ring

/-- The compact-support identity that controls the derivative cost in a
remote shell; the boundary term is zero at both endpoints. -/
theorem shell_derivative_cost {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f)
    (hs : tsupport f ⊆ Icc (1/4:ℝ) (3/4)) :
    (∫ u in (0:ℝ)..1,deriv f u^2) ≤ 16*(∫ u in (0:ℝ)..1,(f u/2-u*deriv f u)^2) := by
  let F (u : ℝ) := u*f u^2
  let G (u : ℝ) := f u^2+2*u*f u*deriv f u
  have hF (u : ℝ) : HasDerivAt F (G u) u := by
    have h := (hasDerivAt_id u).mul ((hf.differentiable (by decide) u).hasDerivAt.pow 2)
    convert h using 1
    · funext t; rfl
    · simp [G]; ring
  have hG : Continuous G := by dsimp [G]; fun_prop (disch := first | exact hf.continuous | exact hf.continuous_deriv le_rfl)
  have hzero : f 1=0 := image_eq_zero_of_notMem_tsupport (fun h => (by norm_num : ¬(1:ℝ)≤3/4) (hs h).2)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun u _ => hF u) (hG.intervalIntegrable ..)
  have hi' : (∫ u in (0:ℝ)..1,G u)=0 := by simpa [F,hzero] using hi
  let P (u : ℝ) := (f u/2-u*deriv f u)^2
  have hpc : Continuous P := by dsimp [P]; fun_prop (disch := first | exact hf.continuous | exact hf.continuous_deriv le_rfl)
  have hbound (u : ℝ) : deriv f u^2 ≤ 16*P u+8*G u := by
    by_cases h : u∈Icc (1/4:ℝ) (3/4)
    · have sq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/4) h.1
      dsimp [P,G]
      nlinarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg (deriv f u)),sq_nonneg (f u)]
    · have hn : u∉tsupport f := fun hu => h (hs hu)
      simp [P,G,image_eq_zero_of_notMem_tsupport hn,deriv_of_notMem_tsupport hn]
  have hb := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) (by norm_num)
    (((hf.continuous_deriv le_rfl).pow 2).intervalIntegrable ..)
    (((continuous_const.mul hpc).add (continuous_const.mul hG)).intervalIntegrable ..) (fun u _ => hbound u)
  change _ ≤ ∫ u in (0:ℝ)..1,16*P u+8*G u at hb
  rw [intervalIntegral.integral_add (f:=fun u => 16*P u) (g:=fun u => 8*G u) ((continuous_const.mul hpc).intervalIntegrable ..) ((continuous_const.mul hG).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hi',mul_zero,add_zero] at hb
  exact hb

/-- Lower bound for the true Hardy norm functional, with the dilation and the
strip parameter independent. The shell is a fixed fraction of the dilation. -/
theorem shell_norm_controls_derivative {M : ℕ} (hM : 4≤M) {a : ℝ} (ha : 0≤a) (hab : a≤beta)
    {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Icc (1/4:ℝ) (3/4)) :
    (∫ u in (0:ℝ)..1,deriv f u^2) ≤ 64*Real.pi*normFunctional M f a := by
  let K := Icc (1/4:ℝ) (3/4)
  let P (u : ℝ) := (f u/2-u*deriv f u)^2
  let G (u : ℝ) := (((M:ℝ)*u)^(2*a)/(1+((M:ℝ)*u)^(-2*(beta-a))))*P u
  have hpc : Continuous P := by dsimp [P]; fun_prop (disch := first | exact hf.continuous | exact hf.continuous_deriv le_rfl)
  have hzp (u : ℝ) (hu : u∉K) : P u=0 := by
    have hn : u∉tsupport f := fun h => hu (hs h)
    simp [P,image_eq_zero_of_notMem_tsupport hn,deriv_of_notMem_tsupport hn]
  have hzg (u : ℝ) (hu : u∉K) : G u=0 := by simp [G,hzp u hu]
  have hiP : Integrable P := by
    apply (integrableOn_iff_integrable_of_support_subset (s:=K) (fun u hu => by by_contra h; exact hu (hzp u h))).mp
    exact hpc.continuousOn.integrableOn_Icc
  have harg (u : ℝ) (hu : u∈K) : 1≤(M:ℝ)*u := by
    have h := mul_le_mul (show (4:ℝ)≤M by exact_mod_cast hM) hu.1 (by norm_num) (Nat.cast_nonneg M)
    linarith
  have hiG : Integrable G := by
    apply (integrableOn_iff_integrable_of_support_subset (s:=K) (fun u hu => by by_contra h; exact hu (hzg u h))).mp
    apply ContinuousOn.integrableOn_Icc
    intro u hu
    have hpos : 0<(M:ℝ)*u := zero_lt_one.trans_le (harg u hu)
    have hden := Real.rpow_pos_of_pos hpos (-2*(beta-a))
    apply ContinuousAt.continuousWithinAt
    dsimp only [G]
    apply ContinuousAt.mul _ hpc.continuousAt
    have hne : 1+((M:ℝ)*u)^(-2*(beta-a))≠0 := by positivity
    fun_prop (disch := first | exact hpos.ne' | exact hne | positivity)
  have hpt (u : ℝ) : P u≤2*G u := by
    by_cases hu : u∈K
    · have hbase := harg u hu
      have hnum := Real.one_le_rpow hbase (show 0≤2*a by linarith)
      have hden := Real.rpow_le_one_of_one_le_of_nonpos hbase (show -2*(beta-a)≤0 by linarith)
      have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hbase) (-2*(beta-a))
      have hratio : 1/2≤((M:ℝ)*u)^(2*a)/(1+((M:ℝ)*u)^(-2*(beta-a))) := by
        apply (le_div_iff₀ (by positivity)).mpr; linarith
      dsimp only [G]
      linarith only [mul_le_mul_of_nonneg_right hratio (show 0≤P u from sq_nonneg _)]
    · simp [hzg u hu,hzp u hu]
  have hcomp := integral_mono hiP (hiG.const_mul 2) hpt
  change (∫ u : ℝ,P u)≤∫ u : ℝ,2*G u at hcomp
  rw [integral_const_mul] at hcomp
  have hpint : (∫ u in (0:ℝ)..1,P u)=∫ u : ℝ,P u := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu; apply hzp; intro h; apply hu; exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hnorm : normFunctional M f a=(2*Real.pi)⁻¹*(∫ u : ℝ,G u) := by
    unfold normFunctional
    congr 1
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi (0:ℝ)) (f:=G) (fun u hu => hzg u (fun h => hu (by exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) h.1)))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu' : 0<u := hu
    dsimp only
    rw [LiLiuMirrorRieszBridge.derivativeWeight_formula hu' (hf.differentiable (by decide) u),mul_pow,Real.sq_sqrt hu'.le]
    have alg (x b q : ℝ) : x*(u*q)/b/u=x/b*q := by
      by_cases hb : b=0
      · simp [hb]
      · field_simp [hu'.ne',hb]
    exact alg _ _ _
  have hcost := shell_derivative_cost hf hs
  change _ ≤ 16*(∫ u in (0:ℝ)..1,P u) at hcost
  rw [hpint] at hcost
  rw [hnorm,show 64*Real.pi*((2*Real.pi)⁻¹*(∫ u : ℝ,G u))=32*(∫ u : ℝ,G u) by field_simp; ring]
  linarith

end LiLiuRemotePulseCost

#print axioms LiLiuRemotePulseCost.midpoints_and_mass
#print axioms LiLiuRemotePulseCost.shell_derivative_cost
#print axioms LiLiuRemotePulseCost.shell_norm_controls_derivative

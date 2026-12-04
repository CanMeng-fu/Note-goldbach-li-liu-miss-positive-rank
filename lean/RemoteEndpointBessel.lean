import RemoteCloseWindowFloor
import RemotePeriodGram

noncomputable section
open MeasureTheory Finset Complex AddCircle Set
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def endpointBox (ε u : ℝ) (b : ℂ) : ℝ → ℂ := (Ioc u (u+ε)).indicator fun _ => b

def endpointTone (n : ℤ) := heightPhase (-2*Real.pi*n)

private theorem box_interval (b : ℂ) (u : ℝ) {ε : ℝ} (hε : 0<ε)
    (hu : 0≤u) (hu' : u+ε≤1) (n : ℤ) :
    (∫ x in (0:ℝ)..1, endpointTone n x*endpointBox ε u b x) =
      b*endpointTone n u*(ε:ℂ)*heightWindow ε (-2*Real.pi*n) := by
  let I := Ioc u (u+ε)
  have hs : I ⊆ Ioc 0 1 := Ioc_subset_Ioc hu hu'
  have he (x : ℝ) : endpointTone n x*endpointBox ε u b x =
      I.indicator (fun x => endpointTone n x*b) x := by
    by_cases hx : x∈I <;> simp [endpointBox,I,hx]
  simp_rw [he]
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr hs,←intervalIntegral.integral_of_le (le_add_of_nonneg_right hε.le),
    intervalIntegral.integral_mul_const]
  have shift (x : ℝ) : endpointTone n (u+x)=endpointTone n u*endpointTone n x := by
    simp only [endpointTone,heightPhase,Complex.ofReal_add,←Complex.exp_add]
    congr 1; ring
  have ht := intervalIntegral.integral_comp_add_left (endpointTone n) u (a:=0) (b:=ε)
  simp only [add_zero] at ht
  rw [←ht]
  simp_rw [shift]
  rw [intervalIntegral.integral_const_mul,heightWindow]
  unfold endpointTone
  field_simp [show (ε:ℂ)≠0 by exact_mod_cast hε.ne']

theorem endpoint_box_sum_memLp {ι : Type*} (S : Finset ι) (x : ι→ℝ) (b : ι→ℂ) (ε : ℝ) :
    MemLp (fun t => ∑ e∈S,endpointBox ε (x e) (b e) t) 2 (volume.restrict (Ioc 0 1)) := by
  apply memLp_finsetSum
  intro e _
  exact memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _ (Or.inr (measure_ne_top _ _))

private theorem box_fourier {ι : Type*} (S : Finset ι) (x : ι→ℝ) (b : ι→ℂ)
    {ε : ℝ} (hε : 0<ε) (hx : ∀ e∈S, 0≤x e ∧ x e+ε≤1) (n : ℤ) :
    fourierCoeffOn (a:=0) (b:=1) zero_lt_one (fun t => ∑ e∈S,endpointBox ε (x e) (b e) t) n =
      ((ε:ℂ)*heightWindow ε (-2*Real.pi*n))*(∑ e∈S,b e*endpointTone n (x e)) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero,div_one,one_smul,smul_eq_mul,fourier_coe_apply,Int.cast_neg,Complex.ofReal_one]
  have he (t : ℝ) : Complex.exp (2*(Real.pi:ℂ)*I*(-(n:ℂ))*(t:ℂ))=endpointTone n t := by
    unfold endpointTone heightPhase; congr 1; push_cast; ring
  simp_rw [he,mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun e he => ?_
    rw [box_interval _ _ hε (hx e he).1 (hx e he).2]; ring
  · intro e he
    have hi : Integrable (endpointBox ε (x e) (b e)) := by
      apply (integrable_indicator_iff measurableSet_Ioc).mpr
      exact integrableOn_const measure_Ioc_lt_top.ne
    exact (hi.intervalIntegrable).continuousOn_mul (by unfold endpointTone heightPhase; fun_prop)

/-- A Fourier sample on the original grid is controlled by a sliding interval
sum of the original coefficients, keeping their signs. -/
theorem endpoint_bessel {ι : Type*} {r : ℕ} (S : Finset ι) (x : ι→ℝ) (b : ι→ℂ)
    {ε : ℝ} (hε : 0<ε) (hx : ∀ e∈S, 0≤x e ∧ x e+ε≤1)
    (freq : Fin r → ℤ) (hf : Function.Injective freq)
    (hsmall : ∀ i, ε*abs (-2*Real.pi*(freq i:ℝ))≤1/4) :
    (ε/2)^2*(∑ i,‖∑ e∈S,b e*endpointTone (freq i) (x e)‖^2) ≤
      ∫ t in (0:ℝ)..1, ‖∑ e∈S,endpointBox ε (x e) (b e) t‖^2 := by
  let F (t : ℝ) := ∑ e∈S,endpointBox ε (x e) (b e) t
  have ha := hasSum_sq_fourierCoeffOn (zero_lt_one : (0:ℝ)<1) (endpoint_box_sum_memLp S x b ε)
  simp only [sub_zero,inv_one,one_smul] at ha
  have hb := ha.summable.sum_le_tsum (univ.image freq) (fun _ _ => sq_nonneg _)
  rw [ha.tsum_eq,sum_image (fun i _ j _ h => hf h)] at hb
  apply le_trans _ hb
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [box_fourier S x b hε hx,norm_mul,mul_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hε.le]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  have h := mul_le_mul_of_nonneg_left (heightWindow_near_lower hε (hsmall i)) hε.le
  linarith only [h]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.endpoint_bessel

import RemoteEndpointBessel

noncomputable section
open Complex Finset MeasureTheory Set
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def endpointOverlap (ε u v : ℝ) := max (ε-|u-v|) 0

private theorem product_step (ε u v : ℝ) (b c d : ℂ) (s : ℝ) :
    (endpointBox ε u b s*conj (endpointBox ε v c s)*d).re =
      (Ioc u (u+ε) ∩ Ioc v (v+ε)).indicator (fun _ => (b*conj c*d).re) s := by
  by_cases hu : s∈Ioc u (u+ε) <;> by_cases hv : s∈Ioc v (v+ε) <;> simp [endpointBox,hu,hv]

theorem endpoint_product_integrable (ε u v : ℝ) (b c d : ℂ) :
    Integrable (fun s => (endpointBox ε u b s*conj (endpointBox ε v c s)*d).re) := by
  simp_rw [product_step]
  apply (integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)).mpr
  exact integrableOn_const (measure_mono (s:=Ioc u (u+ε) ∩ Ioc v (v+ε)) inter_subset_left |>.trans_lt measure_Ioc_lt_top).ne

theorem endpoint_product_integral {ε u v : ℝ} (hu : 0≤u) (hu' : u+ε≤1) (b c d : ℂ) :
    (∫ s in (0:ℝ)..1, (endpointBox ε u b s*conj (endpointBox ε v c s)*d).re) =
      (b*conj c*d).re*endpointOverlap ε u v := by
  simp_rw [product_step]
  have hs : Ioc u (u+ε) ∩ Ioc v (v+ε) ⊆ Ioc 0 1 := inter_subset_left.trans (Ioc_subset_Ioc hu hu')
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator (measurableSet_Ioc.inter measurableSet_Ioc),
    inter_eq_right.mpr hs,Set.Ioc_inter_Ioc,setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_comm]
  congr 1
  unfold endpointOverlap
  change max (min (u+ε) (v+ε)-max u v) 0 = max (ε-|u-v|) 0
  rcases le_total u v with h|h
  · rw [max_eq_right h,min_eq_left (show u+ε≤v+ε by linarith),abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1; ring
  · rw [max_eq_left h,min_eq_right (show v+ε≤u+ε by linarith),abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1; ring

theorem endpoint_norm_expand {ι : Type*} (S : Finset ι) (b : ι→ℂ) :
    ‖∑ e∈S,b e‖^2 = ∑ e∈S,∑ f∈S,(b e*conj (b f)).re := by
  rw [←Complex.ofReal_re (‖∑ e∈S,b e‖^2),Complex.sq_norm,←Complex.mul_conj,map_sum]
  simp only [sum_mul,mul_sum,Complex.re_sum]
  exact sum_comm

theorem interval_sum_values {ι : Type*} (S : Finset ι) (F : ι→ℝ→ℝ)
    (h : ∀ i∈S, IntervalIntegrable (F i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i∈S,F i t) volume 0 1 := by
  have he : (∑ i∈S,F i) = fun t => ∑ i∈S,F i t := by
    funext t
    exact Finset.sum_apply ..
  rw [←he]
  exact IntervalIntegrable.sum S h

set_option maxHeartbeats 1000000 in
theorem endpoint_box_energy {ι : Type*} (S : Finset ι) (x : ι→ℝ) (b : ι→ℂ)
    {ε : ℝ} (hx : ∀ e∈S, 0≤x e ∧ x e+ε≤1) :
    (∫ s in (0:ℝ)..1, ‖∑ e∈S,endpointBox ε (x e) (b e) s‖^2) =
      ∑ e∈S,∑ f∈S,(b e*conj (b f)).re*endpointOverlap ε (x e) (x f) := by
  have hi (e f : ι) := (endpoint_product_integrable ε (x e) (x f) (b e) (b f) 1).intervalIntegrable (a:=0) (b:=1)
  simp only [mul_one] at hi
  simp_rw [endpoint_norm_expand]
  rw [intervalIntegral.integral_finsetSum (fun e _ => interval_sum_values S _ fun f _ => hi e f)]
  refine sum_congr rfl fun e he => ?_
  rw [intervalIntegral.integral_finsetSum (fun f _ => hi e f)]
  refine sum_congr rfl fun f _ => ?_
  simpa only [mul_one] using endpoint_product_integral (v:=x f) (hx e he).1 (hx e he).2 (b e) (b f) 1

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.endpoint_box_energy

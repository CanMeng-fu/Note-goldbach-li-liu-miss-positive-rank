import RemoteEndpointOverlap

noncomputable section
open Complex Finset MeasureTheory Set
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

theorem rectangle_bessel {ι : Type*} {r : ℕ} (S : Finset ι) (x y : ι→ℝ) (b : ι→ℂ)
    {ε : ℝ} (hε : 0<ε) (hx : ∀ e∈S, 0≤x e ∧ x e+ε≤1) (hy : ∀ e∈S, 0≤y e ∧ y e+ε≤1)
    (m n : Fin r → ℤ) (hm : Function.Injective m) (hn : Function.Injective n)
    (hm' : ∀ i, ε*abs (-2*Real.pi*(m i:ℝ))≤1/4) (hn' : ∀ i, ε*abs (-2*Real.pi*(n i:ℝ))≤1/4) :
    (ε/2)^4*(∑ i,∑ j,‖∑ e∈S,b e*endpointTone (n j) (y e)*endpointTone (m i) (x e)‖^2) ≤
      ∑ e∈S,∑ f∈S,(b e*conj (b f)).re*endpointOverlap ε (y e) (y f)*endpointOverlap ε (x e) (x f) := by
  let α := (ε/2)^2
  let B (e : ι) (t : ℝ) := endpointBox ε (x e) (b e) t
  let C (j : Fin r) (e : ι) := b e*endpointTone (n j) (y e)
  let F (j : Fin r) (t : ℝ) := ‖∑ e∈S,endpointBox ε (x e) (C j e) t‖^2
  let H (e f : ι) (t : ℝ) := (B e t*conj (B f t)*(endpointOverlap ε (y e) (y f):ℂ)).re
  have hi (e f : ι) : IntervalIntegrable (H e f) volume 0 1 := (endpoint_product_integrable ..).intervalIntegrable
  have hF (j : Fin r) : IntervalIntegrable (F j) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (endpoint_box_sum_memLp S x (C j) ε).integrable_norm_pow (p:=2) (by decide)
  have hb (j : Fin r) := endpoint_bessel S x (C j) hε hx m hm hm'
  have hc (t : ℝ) := endpoint_bessel S y (fun e => B e t) hε hy n hn hn'
  have pair (j : Fin r) (e : ι) (t : ℝ) : endpointBox ε (x e) (C j e) t =
      B e t*endpointTone (n j) (y e) := by
    by_cases h : t∈Ioc (x e) (x e+ε) <;> simp [endpointBox,C,B,h]
  have bound (t : ℝ) : α*(∑ j,F j t) ≤ ∑ e∈S,∑ f∈S,H e f t := by
    have h := hc t
    rw [endpoint_box_energy S y _ hy] at h
    simpa only [F,pair,H,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,α] using h
  have houter := intervalIntegral.integral_mono_on zero_le_one
    ((interval_sum_values univ F (fun j _ => hF j)).const_mul α)
    (interval_sum_values S _ (fun e _ => interval_sum_values S _ (fun f _ => hi e f)))
    (fun t _ => bound t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j _ => hF j),
    intervalIntegral.integral_finsetSum (fun e _ => interval_sum_values S _ fun f _ => hi e f)] at houter
  have hsum := sum_le_sum (s:=univ) (fun j _ => hb j)
  have hchain := (mul_le_mul_of_nonneg_left hsum (sq_nonneg (ε/2))).trans houter
  conv_lhs => rw [sum_comm]
  refine (le_of_eq ?_).trans (hchain.trans_eq ?_)
  · simp only [←mul_sum,C]
    ring
  · refine sum_congr rfl fun e he => ?_
    rw [intervalIntegral.integral_finsetSum (fun f _ => hi e f)]
    refine sum_congr rfl fun f _ => ?_
    have h := endpoint_product_integral (v:=x f) (hx e he).1 (hx e he).2 (b e) (b f)
      (endpointOverlap ε (y e) (y f):ℂ)
    simpa only [H,B,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using h

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.rectangle_bessel

import ConditionalGoldbach.Proofs.BaselineEuler
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section

open Filter Set Complex Finset ConditionalGoldbach
open scoped Topology

namespace LiLiuRemoteBaseline

set_option maxHeartbeats 800000

private def goodProduct (N : ℕ) (w : ℂ) := ∏' p, (1 + baselineEulerTerm N p w)

private theorem stationary_combination {f : ℂ → ℂ} {v : ℂ} (hf : HasDerivAt f v 1) :
    HasDerivAt (fun w : ℂ => 1 + (2*f (1+w) - f (1+2*w))) 0 0 := by
  have inner₁ : HasDerivAt (fun w : ℂ => 1+w) 1 0 := (hasDerivAt_id (0:ℂ)).const_add 1
  have inner₂ : HasDerivAt (fun w : ℂ => 1+2*w) 2 0 := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id' (0:ℂ)).const_mul 2).const_add 1
  have h₁' : HasDerivAt f v (1+(0:ℂ)) := by rw [add_zero]; exact hf
  have h₂' : HasDerivAt f v (1+2*(0:ℂ)) := by rw [mul_zero,add_zero]; exact hf
  have h₁ : HasDerivAt (fun w : ℂ => f (1+w)) (v*1) 0 :=
    h₁'.comp (h := fun w : ℂ => 1+w) 0 inner₁
  have h₂ : HasDerivAt (fun w : ℂ => f (1+2*w)) (v*2) 0 :=
    h₂'.comp (h := fun w : ℂ => 1+2*w) 0 inner₂
  have h : HasDerivAt (fun w : ℂ => 1 + (2*f (1+w)-f (1+2*w))) (2*(v*1)-v*2) 0 :=
    ((h₁.const_mul 2).sub h₂).const_add 1
  rwa [show 2*(v*1)-v*2=0 by ring] at h

private theorem term_derivative_zero (N p : ℕ) :
    HasDerivAt (fun w : ℂ => 1+baselineEulerTerm N p w) 0 0 :=
  stationary_combination ((densityEulerTerm_differentiable N p 1).hasDerivAt)

theorem good_product_stationary (N : ℕ) : HasDerivAt (goodProduct N) 0 0 := by
  let U := {w : ℂ | -(1/4:ℝ)<w.re}
  let F := fun k : ℕ => fun w : ℂ => ∏ p ∈ range k, (1+baselineEulerTerm N p w)
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have mem : (0:ℂ) ∈ U := by dsimp [U]; norm_num
  have hs : Summable (fun p => 9*‖LSeries.term 1 (3/2:ℂ) p‖) :=
    ((LSeriesSummable_one_iff.mpr (by norm_num : (1:ℝ)<(3/2:ℂ).re)).norm).mul_left 9
  have hu : TendstoLocallyUniformlyOn F (goodProduct N) atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).2
    intro K hKU hK
    exact (hs.hasProdUniformlyOn_nat_one_add hK
      (Eventually.of_forall (fun p w hw => baselineEulerTerm_bound N p w (hKU hw)))
      (fun p => (baselineEulerTerm_differentiable N p).continuous.continuousOn)).tendstoUniformlyOn_finsetRange
  have hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) U := .of_forall fun k =>
    (Differentiable.fun_finsetProd (fun p _ => (differentiable_const 1).add
      (baselineEulerTerm_differentiable N p))).differentiableOn
  have zero (k : ℕ) : deriv (F k) 0 = 0 := by
    have h := HasDerivAt.fun_finsetProd (u := range k) (fun p _ => term_derivative_zero N p)
    simpa [F] using h.deriv
  have hlim := (hu.deriv hF ho).tendsto_at mem
  have stat : deriv (goodProduct N) 0 = 0 :=
    tendsto_nhds_unique hlim (by simpa only [Function.comp_apply,zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0)))
  simpa only [stat] using ((hu.differentiableOn hF ho).differentiableAt (ho.mem_nhds mem)).hasDerivAt

/-- The conductor correction in the odd prime-pair model. -/
def conductorCorrection (N : ℕ) : ℂ := ∑ p ∈ N.primeFactors, Complex.log p / ((p:ℂ)-1)

private theorem finite_product_derivative (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    HasDerivAt (fun w : ℂ => ∏ p ∈ S, (1-(p:ℂ)^(-1-w)))
      ((∏ p ∈ S, (1-(p:ℂ)^(-1-(0:ℂ)))) * (∑ p ∈ S, Complex.log p/((p:ℂ)-1))) 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0:ℂ) (1:ℂ))
  | @insert p S hp ih =>
    have pp := pr p (mem_insert_self p S)
    have n0 : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
    have n1 : (p:ℂ)-1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast pp.ne_one)
    have harg : HasDerivAt (fun w : ℂ => -1-w) (-1) 0 := by
      simpa [Pi.sub_def] using (hasDerivAt_const (0:ℂ) (-1:ℂ)).sub (hasDerivAt_id (0:ℂ))
    have hf := (harg.const_cpow (c := (p:ℂ)) (Or.inl n0)).const_sub 1
    have hl : HasDerivAt (fun w : ℂ => 1-(p:ℂ)^(-1-w))
        ((1-(p:ℂ)^(-1-(0:ℂ)))*(Complex.log p/((p:ℂ)-1))) 0 := by
      convert hf using 1
      simp only [sub_zero,cpow_neg_one]
      field_simp
    have ht := hl.mul (ih (fun q hq => pr q (mem_insert_of_mem hq)))
    simp only [prod_insert hp, sum_insert hp]
    convert ht using 1
    ring

/-- The full normalized Euler product of the frozen kernel has its exact first
derivative at the pole. Only the prime factors of the modulus contribute. -/
theorem normalized_baseline_derivative (N : ℕ) (he : Even N) (hp : 0 < N) :
    HasDerivAt (fun w => (singularSeries N : ℂ)*baselineProductR N w)
      (conductorCorrection N) 0 := by
  let f := fun w : ℂ => ∏ p ∈ N.primeFactors, (1-(p:ℂ)^(-1-w))
  have eq (w : ℂ) : baselineProductR N w = f w*goodProduct N w := by
    unfold baselineProductR f goodProduct
    congr 1
    exact (tprod_congr (fun p => baselineEulerTerm_eq N p w)).symm
  have hb := finite_product_derivative N.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
  have h := (hb.mul (good_product_stationary N)).const_mul (singularSeries N : ℂ)
  have mass := baselineProductR_zero N he hp
  rw [eq] at mass
  simp only [eq]
  convert h using 1
  change conductorCorrection N = (singularSeries N : ℂ) * ((f 0 * conductorCorrection N) * goodProduct N 0 + f 0 * 0)
  linear_combination -conductorCorrection N * mass

end LiLiuRemoteBaseline

#print axioms LiLiuRemoteBaseline.good_product_stationary
#print axioms LiLiuRemoteBaseline.normalized_baseline_derivative

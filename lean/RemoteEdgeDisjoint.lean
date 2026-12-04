import RemoteEdgeOverlap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contribution from ordered pairs of edges with four distinct vertices. -/
def edgeDisjoint (A : ι → ι → ℂ) : ℝ :=
  ∑ p, ∑ q, ∑ u, ∑ v, if p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v) then
    (A p q * conj (A u v)).re else 0

theorem edge_total_eq_disjoint_add_overlap (A : ι → ι → ℂ) (hdiag : ∀ p, A p p=0) :
    ‖∑ p, ∑ q, A p q‖^2 = edgeDisjoint A + edgeOverlap A := by
  have hx : (∑ p, ∑ q, A p q)*conj (∑ u, ∑ v, A u v) =
      ∑ p, ∑ q, ∑ u, ∑ v, A p q*conj (A u v) := by
    simp only [map_sum,sum_mul]
    simp only [mul_sum]
  have hr := congrArg Complex.re hx
  simp only [Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re,Complex.re_sum] at hr
  rw [hr]
  unfold edgeDisjoint edgeOverlap
  simp only [←sum_add_distrib]
  apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : p=u ∨ p=v ∨ q=u ∨ q=v
  · simp [h]
  · by_cases h1 : p=q <;> by_cases h2 : u=v <;> simp_all

private theorem double_sub_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (T : ℝ) :
    (∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, (f (u-v)+g (u-v))) =
      (∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, f (u-v)) +
      (∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, g (u-v)) := by
  have hinner (u : ℝ) :
      (∫ v in (0:ℝ)..T, (f (u-v)+g (u-v))) =
      (∫ v in (0:ℝ)..T, f (u-v))+(∫ v in (0:ℝ)..T, g (u-v)) :=
    intervalIntegral.integral_add ((hf.comp (continuous_const.sub continuous_id)).intervalIntegrable ..)
      ((hg.comp (continuous_const.sub continuous_id)).intervalIntegrable ..)
  have hcont (F : ℝ → ℝ) (hF : Continuous F) :
      Continuous (fun u => ∫ v in (0:ℝ)..T, F (u-v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun u v : ℝ => F (u-v))
      (hF.comp (continuous_fst.sub continuous_snd)) 0 T
  simp_rw [hinner]
  exact intervalIntegral.integral_add ((hcont f hf).intervalIntegrable ..) ((hcont g hg).intervalIntegrable ..)

omit [DecidableEq ι] in
private theorem continuous_four_sum (A : ℝ → ι → ι → ℂ) (hA : ∀ p q, Continuous (fun t => A t p q))
    (P : ι → ι → ι → ι → Prop) [∀ p q u v, Decidable (P p q u v)] :
    Continuous (fun t => ∑ p, ∑ q, ∑ u, ∑ v,
      if P p q u v then (A t p q*conj (A t u v)).re else 0) := by
  apply continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
  by_cases h : P p q u v
  · simp only [ite_eq_left h]
    exact Complex.continuous_re.comp ((hA p q).mul (Complex.continuous_conj.comp (hA u v)))
  · simp only [ite_eq_right h]
    exact continuous_const

theorem edge_height_energy_split {r : ℕ} (A : Fin r → Fin r → ℝ → ι → ι → ℂ)
    (hdiag : ∀ i j t p, A i j t p p=0) (hcont : ∀ i j p q, Continuous (fun t => A i j t p q))
    (T : ℝ) :
    (∑ i, ∑ j, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, ‖∑ p, ∑ q, A i j (u-v) p q‖^2) =
      (∑ i, ∑ j, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, edgeDisjoint (A i j (u-v))) +
      (∑ i, ∑ j, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, edgeOverlap (A i j (u-v))) := by
  simp only [←sum_add_distrib]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have eqn (u v : ℝ) := edge_total_eq_disjoint_add_overlap (A i j (u-v)) (hdiag i j (u-v))
  simp_rw [eqn]
  exact double_sub_add (fun t => edgeDisjoint (A i j t)) (fun t => edgeOverlap (A i j t))
    (continuous_four_sum (A i j) (hcont i j) (fun p q u v => p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v)))
    (continuous_four_sum (A i j) (hcont i j) (fun p q u v => p=u ∨ p=v ∨ q=u ∨ q=v)) T

theorem height_sum_abs_bound {r : ℕ} (f : Fin r → Fin r → ℝ → ℝ)
    {e T : ℝ} (hT : 0 ≤ T) (he : ∀ i j t, |t| ≤ T → |f i j t| ≤ e) :
    |∑ i, ∑ j, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, f i j (u-v)| ≤ (r:ℝ)^2*e*T^2 := by
  have hdouble (i j : Fin r) : |∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, f i j (u-v)| ≤
      e*T*T := by
    have interval {F : ℝ → ℝ} {C : ℝ} (hF : ∀ x ∈ Set.Ioc 0 T, |F x| ≤ C) :
        |∫ x in (0:ℝ)..T, F x| ≤ C*T := by
      simpa only [Set.uIoc_of_le hT,Real.norm_eq_abs,sub_zero,abs_of_nonneg hT] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=T) (f:=F)
          (fun x hx => by rw [Set.uIoc_of_le hT] at hx; exact hF x hx))
    apply interval
    intro u hu
    apply interval
    intro v hv
    exact he i j (u-v) (abs_le.mpr ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩)
  calc
    _ ≤ ∑ i, ∑ j, |∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, f i j (u-v)| :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
    _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, e*T*T :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hdouble i j
    _ = _ := by simp; ring

theorem edge_height_overlap_bound {r : ℕ} (A : Fin r → Fin r → ℝ → ι → ι → ℂ)
    {e T : ℝ} (hT : 0 ≤ T) (he : ∀ i j t, |t| ≤ T → |edgeOverlap (A i j t)| ≤ e) :
    |∑ i, ∑ j, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, edgeOverlap (A i j (u-v))| ≤ (r:ℝ)^2*e*T^2 :=
  height_sum_abs_bound (fun i j t => edgeOverlap (A i j t)) hT he

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.edge_total_eq_disjoint_add_overlap
#print axioms LiLiuRemoteSelberg.edge_height_energy_split
#print axioms LiLiuRemoteSelberg.height_sum_abs_bound
#print axioms LiLiuRemoteSelberg.edge_height_overlap_bound

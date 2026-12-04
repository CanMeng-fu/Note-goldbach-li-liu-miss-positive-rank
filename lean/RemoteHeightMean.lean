import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

noncomputable section
open Finset MeasureTheory Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def heightPhase (w t : ℝ) : ℂ := Complex.exp ((w:ℂ)*I*(t:ℂ))

private theorem phase_product (u v t : ℝ) :
    heightPhase u t * conj (heightPhase v t) = heightPhase (u-v) t := by
  simp only [heightPhase,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,←Complex.exp_add,
    Complex.ofReal_sub]
  congr 1
  ring

theorem height_phase_integral {w : ℝ} (hw : w≠0) (T : ℝ) :
    ‖∫ t in (0:ℝ)..T, heightPhase w t‖ ≤ 2/|w| := by
  have hc : (w:ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) I_ne_zero
  simp only [heightPhase,integral_exp_mul_complex hc,ofReal_zero,mul_zero,exp_zero,norm_div,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have hn := norm_sub_le (Complex.exp ((w:ℂ)*I*(T:ℂ))) 1
  norm_num [Complex.norm_exp] at hn
  exact hn

/-- Exact finite mean-square expansion before bounding the off-diagonal terms. -/
theorem height_mean_square_expansion {ι : Type*} (S : Finset ι) (a : ι→ℂ) (w : ι→ℝ) (T : ℝ) :
    ((∫ t in (0:ℝ)..T, ‖∑ i ∈ S, a i*heightPhase (w i) t‖^2 : ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (∫ t in (0:ℝ)..T, (a i*conj (a j))*heightPhase (w i-w j) t) := by
  classical
  let F := fun t => ∑ i ∈ S, a i*heightPhase (w i) t
  let b (i j : ι) (t : ℝ) := (a i*conj (a j))*heightPhase (w i-w j) t
  have hcont (i j : ι) : Continuous (b i j) := by dsimp [b,heightPhase]; fun_prop
  have hp (t : ℝ) : ((‖F t‖^2:ℝ):ℂ) = ∑ i ∈ S, ∑ j ∈ S, b i j t := by
    rw [Complex.ofReal_pow,←Complex.mul_conj']
    simp only [F,map_sum,map_mul,sum_mul,mul_sum]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [b]
    rw [←phase_product]
    ring
  have hint : ((∫ t in (0:ℝ)..T, ‖F t‖^2 : ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (∫ t in (0:ℝ)..T, b i j t) := by
    rw [←intervalIntegral.integral_ofReal]
    simp_rw [hp]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (continuous_finsetSum S (fun j _ => hcont i j)).intervalIntegrable _ _)]
    exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum (fun j _ => (hcont i j).intervalIntegrable _ _)
  exact hint

/-- Mean square at a common vertical translation for a finite set of
separated real frequencies, including the finite averaging error. -/
theorem height_mean_square_le {ι : Type*} (S : Finset ι) (a : ι→ℂ) (w : ι→ℝ)
    {Δ T : ℝ} (hΔ : 0<Δ) (hT : 0≤T)
    (hgap : ∀ i∈S, ∀ j∈S, i≠j → Δ ≤ |w i-w j|) :
    (∫ t in (0:ℝ)..T, ‖∑ i ∈ S, a i*heightPhase (w i) t‖^2) ≤
      (T+2/Δ*S.card)*(∑ i ∈ S, ‖a i‖^2) := by
  classical
  let F := fun t => ∑ i ∈ S, a i*heightPhase (w i) t
  let b (i j : ι) (t : ℝ) := (a i*conj (a j))*heightPhase (w i-w j) t
  have hint : ((∫ t in (0:ℝ)..T, ‖F t‖^2 : ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (∫ t in (0:ℝ)..T, b i j t) := height_mean_square_expansion S a w T
  have bound (i : ι) (hi : i∈S) (j : ι) (hj : j∈S) :
      ‖∫ t in (0:ℝ)..T, b i j t‖ ≤ (if j=i then T*‖a i‖^2 else 0)+2/Δ*(‖a i‖*‖a j‖) := by
    by_cases he : j=i
    · subst j
      simp [b,heightPhase,Complex.mul_conj',abs_of_nonneg hT]
      positivity
    · have hg := hgap i hi j hj (Ne.symm he)
      have hw := lt_of_lt_of_le hΔ hg
      dsimp only [b]
      rw [intervalIntegral.integral_const_mul,norm_mul,norm_mul,Complex.norm_conj,ite_eq_right he,zero_add,mul_comm (2/Δ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (height_phase_integral (sub_ne_zero.mpr (fun h => (ne_of_gt hw) (by simp [h]))) T).trans
        (div_le_div_of_nonneg_left (by norm_num) hΔ hg)
  have hle : (∫ t in (0:ℝ)..T, ‖F t‖^2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ((if j=i then T*‖a i‖^2 else 0)+2/Δ*(‖a i‖*‖a j‖)) := by
    calc
      _ ≤ ‖((∫ t in (0:ℝ)..T, ‖F t‖^2 : ℝ):ℂ)‖ := by
        simpa only [Complex.norm_real,Real.norm_eq_abs] using (le_abs_self _)
      _ ≤ _ := by
        rw [hint]
        exact (norm_sum_le ..).trans (sum_le_sum fun i hi => (norm_sum_le ..).trans (sum_le_sum (bound i hi)))
  have hdouble : (∑ i ∈ S, ∑ j ∈ S, 2/Δ*(‖a i‖*‖a j‖)) = 2/Δ*(∑ i ∈ S, ‖a i‖)^2 := by
    simp only [sq,mul_sum,sum_mul]
    exact sum_comm
  have hsum := sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun i => ‖a i‖)
  change (∫ t in (0:ℝ)..T, ‖F t‖^2) ≤ _
  apply hle.trans
  simp only [sum_add_distrib,sum_ite_eq']
  have hdiag : (∑ i ∈ S, if i∈S then T*‖a i‖^2 else 0) = T*∑ i ∈ S, ‖a i‖^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => ite_eq_left hi
  have hh := mul_le_mul_of_nonneg_left hsum (show 0≤2/Δ by positivity)
  rw [hdouble,hdiag]
  linarith only [hh]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.height_mean_square_le


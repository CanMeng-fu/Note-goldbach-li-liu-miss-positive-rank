import Conjectures.Goldbach.BulkDensityOne

noncomputable section
open Finset MeasureTheory GoldbachMajorArc BulkCircle

namespace LiLiuBulkMass

private lemma phase_integral (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ)*t)) = if m=0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m; simp [phase]
  let c : ℂ := (m : ℂ)*(2*Real.pi*Complex.I)
  have he (t : ℝ) : phase ((m : ℝ)*t) = Complex.exp (c*(t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hm)
    (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm,c,Complex.exp_int_mul_two_pi_mul_I]

lemma coefficient_formula (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (∑ k ∈ s, (w k : ℂ)*phase ((k : ℝ)*t))^2*phase (-(n : ℝ)*t)) =
      ((∑ k ∈ s, ∑ j ∈ s, if k+j=n then w k*w j else 0 : ℝ) : ℂ) := by
  let term (k j : ℕ) (t : ℝ) :=
    ((w k : ℂ)*(w j : ℂ))*phase ((((k : ℤ)+j-n : ℤ) : ℝ)*t)
  have cont (k j : ℕ) : Continuous (term k j) := by dsimp [term,phase]; fun_prop
  have pt (t : ℝ) : (∑ k ∈ s, (w k : ℂ)*phase ((k : ℝ)*t))^2*phase (-(n : ℝ)*t) =
      ∑ k ∈ s, ∑ j ∈ s, term k j t := by
    simp only [sq,sum_mul,mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    dsimp [term]
    push_cast
    rw [show ((k : ℝ)+j-n)*t = ((k : ℝ)*t+j*t)+ -(n : ℝ)*t by ring,
      BulkCircle.phase_add, BulkCircle.phase_add]
    ring
  simp_rw [pt]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (continuous_finsetSum s (fun j _ => cont k j)).intervalIntegrable _ _),
    Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (cont k j).intervalIntegrable _ _), Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  simp only [term,intervalIntegral.integral_const_mul,phase_integral]
  by_cases h : k+j=n
  · simp [h,show (k : ℤ)+j-n=0 by omega]
  · simp [h,show (k : ℤ)+j-n≠0 by omega]

theorem mask_coefficient_le {x L D n : ℕ} (hux : L+D+1≤x)
    (win : ∀ k, L<k → k≤L+D+1 → k∈BulkCircle.band x) :
    (∫ t in (0 : ℝ)..1, BulkCircle.integrand L D n t).re ≤ BulkCircle.rep x n := by
  let s := (range (x+1)).filter (fun k => L<k ∧ k≤L+D+1)
  have hs (k : ℕ) (hk : k ∈ s) : k ∈ band x :=
    win _ (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2
  have hphase (t : ℝ) : S L D t = ∑ k ∈ s, (primeWeight k : ℂ)*phase ((k : ℝ)*t) := by
    rw [as_mask x L D hux]
    dsimp only [s]
    rw [sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases h : L<k ∧ k≤L+D+1 <;> simp [ww,h]
  simp only [integrand,hphase,coefficient_formula,Complex.ofReal_re]
  have row (k : ℕ) : (∑ j ∈ s, if k+j=n then primeWeight k*primeWeight j else 0) =
      if n-k ∈ s ∧ k≤n then primeWeight k*primeWeight (n-k) else 0 := by
    by_cases h : n-k ∈ s ∧ k≤n
    · rw [ite_eq_left h, sum_eq_single_of_mem (n-k) h.1]
      · simp [Nat.add_sub_of_le h.2]
      · intro j _ hj
        exact ite_eq_right (by omega)
    · rw [ite_eq_right h]
      exact sum_eq_zero fun j hj => ite_eq_right (by intro e; exact h ⟨by rwa [show n-k=j by omega], by omega⟩)
  simp_rw [row]
  rw [←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hk,hd,hn⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hs _ hk, hs _ hd, hn⟩
  · intro k _ _
    exact mul_nonneg (pw_nonneg _) (pw_nonneg _)

end LiLiuBulkMass

#print axioms LiLiuBulkMass.mask_coefficient_le

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

noncomputable section
open Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def edgeRow (A : ι → ι → ℂ) (p : ι) : ℂ := ∑ q, A p q
def edgeCol (A : ι → ι → ℂ) (p : ι) : ℂ := ∑ q, A q p

/-- Sum over ordered pairs of directed edges with at least one common endpoint. -/
def edgeOverlap (A : ι → ι → ℂ) : ℝ :=
  ∑ p, ∑ q, ∑ u, ∑ v, if p=u ∨ p=v ∨ q=u ∨ q=v then (A p q * conj (A u v)).re else 0

private theorem shared_sum (A : ι → ι → ℂ) (hdiag : ∀ p, A p p=0) {p q : ι} (hne : p≠q) :
    (∑ u, ∑ v, if p=u ∨ p=v ∨ q=u ∨ q=v then A u v else 0) =
      (edgeRow A p+edgeCol A p) + (edgeRow A q+edgeCol A q) - A p q - A q p := by
  have point (u v : ι) :
      (if p=u ∨ p=v ∨ q=u ∨ q=v then A u v else 0) =
        (if u=p then A u v else 0) + (if v=p then A u v else 0) +
        (if u=q then A u v else 0) + (if v=q then A u v else 0) -
        (if u=p then (if v=q then A u v else 0) else 0) -
        (if u=q then (if v=p then A u v else 0) else 0) := by
    by_cases hup : u=p <;> by_cases huq : u=q <;> by_cases hvp : v=p <;> by_cases hvq : v=q <;>
      simp_all [eq_comm]
  simp_rw [point]
  simp only [sum_sub_distrib,sum_add_distrib]
  have swap_row (x : ι) : (∑ u, ∑ v, if u=x then A u v else 0) = edgeRow A x := by
    rw [sum_comm]
    simp [edgeRow]
  have single (x y : ι) :
      (∑ u, ∑ v, if u=x then (if v=y then A u v else 0) else 0) = A x y := by
    rw [sum_comm]
    simp
  simp only [swap_row,single,sum_ite_eq',mem_univ,ite_true,edgeCol]
  ring

theorem edge_overlap_eq (A : ι → ι → ℂ) (hdiag : ∀ p, A p p=0) :
    edgeOverlap A = (∑ p, ‖edgeRow A p+edgeCol A p‖^2) -
      (∑ p, ∑ q, ‖A p q‖^2) - ∑ p, ∑ q, (A p q * conj (A q p)).re := by
  let f := fun p => edgeRow A p+edgeCol A p
  have block (p q : ι) :
      (∑ u, ∑ v, if p=u ∨ p=v ∨ q=u ∨ q=v then (A p q*conj (A u v)).re else 0) =
      (A p q*conj (f p + f q - A p q - A q p)).re := by
    by_cases h : p=q
    · subst q
      simp [hdiag]
    rw [show f p+f q-A p q-A q p = _ from (shared_sum A hdiag h).symm]
    simp only [map_sum,mul_sum,Complex.re_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split <;> simp_all
  have hs : (∑ p, ∑ q, (A p q*conj (f p) + A p q*conj (f q))) =
      ∑ p, f p*conj (f p) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun p q => A p q*conj (f q)), ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by
      rw [←sum_mul,←sum_mul,←add_mul]
      rfl
  unfold edgeOverlap
  simp_rw [block,map_sub,map_add,mul_sub,mul_add,Complex.sub_re,Complex.add_re]
  simp only [sum_sub_distrib]
  have hs' := congrArg Complex.re hs
  simp only [Complex.re_sum,Complex.add_re,Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re] at hs' ⊢
  rw [hs']

theorem abs_edge_overlap_le (A : ι → ι → ℂ) (hdiag : ∀ p, A p p=0) :
    |edgeOverlap A| ≤ 2*(∑ p, (‖edgeRow A p‖^2+‖edgeCol A p‖^2)) +
      2*(∑ p, ∑ q, ‖A p q‖^2) := by
  let P := ∑ p, ‖edgeRow A p+edgeCol A p‖^2
  let D := ∑ p, ∑ q, ‖A p q‖^2
  let J := ∑ p, ∑ q, (A p q*conj (A q p)).re
  have hP : P ≤ 2*(∑ p, (‖edgeRow A p‖^2+‖edgeCol A p‖^2)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (edgeRow A p) (edgeCol A p)) 2
    nlinarith only [hh,sq_nonneg (‖edgeRow A p‖ - ‖edgeCol A p‖)]
  have hJ : |J| ≤ D := by
    change |∑ p, ∑ q, (A p q*conj (A q p)).re| ≤ _
    calc
      _ ≤ ∑ p, ∑ q, |(A p q*conj (A q p)).re| :=
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ => abs_sum_le_sum_abs ..)
      _ ≤ ∑ p, ∑ q, (‖A p q‖^2 + ‖A q p‖^2)/2 := by
        apply sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
        have hh := Complex.abs_re_le_norm (A p q*conj (A q p))
        rw [norm_mul,Complex.norm_conj] at hh
        nlinarith only [hh,sq_nonneg (‖A p q‖-‖A q p‖)]
      _ = D := by simp only [←sum_div,sum_add_distrib]; rw [sum_comm (f:=fun p q => ‖A q p‖^2)]; dsimp [D]; ring
  rw [edge_overlap_eq A hdiag]
  change |P-D-J| ≤ _
  have hP0 : 0≤P := by dsimp [P]; positivity
  have hD0 : 0≤D := by dsimp [D]; positivity
  have hh : |P-D-J| ≤ |P|+|D|+|J| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  rw [abs_of_nonneg hP0,abs_of_nonneg hD0] at hh
  linarith only [hh,hP,hJ]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.edge_overlap_eq
#print axioms LiLiuRemoteSelberg.abs_edge_overlap_le

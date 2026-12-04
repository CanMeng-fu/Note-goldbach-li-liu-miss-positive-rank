import Mathlib

open Finset

namespace LiLiuRemoteSelberg

/-- Ordered pairs of different elements in the same residue class modulo `N`. -/
def sameClassEdges (S : Finset ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun x => x.1 ≠ x.2 ∧ x.1 % N = x.2 % N)

theorem sameClassEdges_card_lower (S : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (hsize : 2 * N ≤ S.card) :
    (S.card : ℝ) ^ 2 / (2 * (N : ℝ)) ≤ ((sameClassEdges S N).card : ℝ) := by
  let B := (S ×ˢ S).filter (fun x => x.1 % N = x.2 % N)
  let F (a : ℕ) := S.filter (fun n => n % N = a)
  have hS : S.card = ∑ a ∈ range N, (F a).card :=
    card_eq_sum_card_fiberwise (f := fun n : ℕ => n % N)
      (fun n _ => mem_range.mpr (Nat.mod_lt n hN))
  have hfib (a : ℕ) : B.filter (fun x => x.1 % N = a) = F a ×ˢ F a := by
    ext x
    simp only [B, F, mem_filter, mem_product]
    grind
  have hB : B.card = ∑ a ∈ range N, (F a).card ^ 2 := by
    have hh := card_eq_sum_card_fiberwise (s := B) (t := range N)
      (f := fun x : ℕ × ℕ => x.1 % N) (fun x _ => mem_range.mpr (Nat.mod_lt x.1 hN))
    simpa only [hfib, card_product, sq] using hh
  have he : B.filter (fun x => x.1 ≠ x.2) = sameClassEdges S N := by
    ext x
    simp only [B, sameClassEdges, mem_filter]
    tauto
  have hd : B.filter (fun x => ¬x.1 ≠ x.2) = S.diag := by
    ext x
    simp only [B, mem_filter, mem_product, mem_diag, not_not]
    grind
  have hsplit := card_filter_add_card_filter_not (s := B) (fun x => x.1 ≠ x.2)
  rw [he, hd, diag_card] at hsplit
  have hSr : (S.card : ℝ) = ∑ a ∈ range N, ((F a).card : ℝ) := by exact_mod_cast hS
  have hBr : (B.card : ℝ) = ∑ a ∈ range N, ((F a).card : ℝ) ^ 2 := by exact_mod_cast hB
  have hc := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun a => ((F a).card : ℝ))
  rw [← hSr, card_range, ← hBr] at hc
  have hsplitr : ((sameClassEdges S N).card : ℝ) + (S.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast hsplit
  have hr : (2 : ℝ) * N ≤ S.card := by exact_mod_cast hsize
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr
  rw [← hsplitr] at hc
  nlinarith only [hc, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) S.card)]

#print axioms sameClassEdges_card_lower

end LiLiuRemoteSelberg

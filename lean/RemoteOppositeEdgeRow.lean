import RemoteOppositeEdgeProgression
import RemoteReciprocalProgression

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

private theorem shifted_progression_mass {B g M : ℕ} (hB : 0<B) (hg : 0<g)
    (E : Finset ℕ) (hE : ∀ n∈E,B≤n ∧ n≤M) (hclass : ∀ a∈E, ∀ b∈E, a ≡ b [MOD g]) :
    (∑ n∈E,1/(n:ℝ)) ≤ 1/(B:ℝ)+(1+Real.log M)/(g:ℝ) := by
  classical
  by_cases h : E.Nonempty
  · obtain ⟨x,hx⟩ := h
    let A := E.filter (fun n => n<g)
    let F := E.filter (fun n => ¬n<g)
    have hA : A.card≤1 := card_le_one.mpr (by
      intro n hn m hm
      obtain ⟨hn,hl⟩ := mem_filter.mp hn
      obtain ⟨hm,hr⟩ := mem_filter.mp hm
      exact (hclass n hn m hm).eq_of_lt_of_lt hl hr)
    have ha : (∑ n∈A,1/(n:ℝ))≤1/(B:ℝ) := calc
      _ ≤ ∑ _n∈A,1/(B:ℝ) := sum_le_sum (fun n hn => one_div_le_one_div_of_le (Nat.cast_pos.mpr hB)
        (Nat.cast_le.mpr (hE n (mem_filter.mp hn).1).1))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hA)
    have hsub : F⊆(Icc g M).filter (fun n => n%g=x%g) := by
      intro n hn
      obtain ⟨hn,hg'⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt hg',(hE n hn).2⟩,hclass n hn x hx⟩
    have hf := (sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => 1/(n:ℝ)) hsub (fun _ _ _ => by positivity)).trans
      (reciprocal_progression_le (A:=M) hg (x%g))
    exact (sum_filter_add_sum_filter_not E (fun n => n<g) (fun n => 1/(n:ℝ))).symm.le.trans (add_le_add ha hf)
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    positivity [Real.log_natCast_nonneg M]

/-- In an opposite-sign determinant row at most one endpoint falls below
the progression step p*(N/2). The other reciprocal weights save that full step. -/
theorem opposite_edge_row_mass {N B : ℕ} {D : ℝ} {i : ℕ×ℕ}
    (hN : 2≤N) (he : Even N) (hi : i∈offHeightEdges N D) (hB : 0<B)
    (E : Finset (ℕ×ℕ)) (l : ℤ) (hE : ∀ j∈E, j∈offHeightEdges N D ∧ B≤j.1 ∧ oppositeEdges N i j ∧ slopeDet i j=l) :
    let M := ⌊Real.exp (D*Real.log N)⌋₊
    (∑ j∈E,1/(j.1:ℝ)) ≤ 1/(B:ℝ)+(1+Real.log M)/((i.1*(N/2):ℕ):ℝ) := by
  intro M
  let g := i.1*(N/2)
  have hgeo := off_edge_geometry hi
  have hg : 0<g := Nat.mul_pos hgeo.1 (Nat.div_pos hN (by decide))
  have hinj : Set.InjOn Prod.fst (E:Set (ℕ×ℕ)) := by
    intro j hj k hk hh
    have h₁ := (hE j hj).2.2.2
    have h₂ := (hE k hk).2.2.2
    change j.1=k.1 at hh
    have hdet := h₁.trans h₂.symm
    dsimp only [slopeDet] at hdet
    rw [hh] at hdet
    have hmul := sub_right_inj.mp hdet
    exact Prod.ext hh (by exact_mod_cast mul_right_cancel₀ (Nat.cast_ne_zero.mpr hgeo.1.ne' : (i.1:ℤ)≠0) hmul)
  rw [←sum_image (f:=fun n : ℕ => 1/(n:ℝ)) hinj]
  apply shifted_progression_mass (g:=g) hB hg
  · intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact ⟨(hE j hj).2.1,(off_edge_geometry (hE j hj).1).2.1⟩
  · intro n hn m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact opposite_edge_row_modEq (by omega) he hi (hE j hj).2.2.1 (hE k hk).2.2.1
      ((hE j hj).2.2.2.trans (hE k hk).2.2.2.symm)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.opposite_edge_row_mass

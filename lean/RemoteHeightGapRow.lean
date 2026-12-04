import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

private theorem one_side {ι : Type*} [DecidableEq ι] (A : Finset ι) (d : ι → ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) (hmin : ∀ j ∈ A, Δ ≤ d j)
    (hgap : ∀ j ∈ A, ∀ k ∈ A, j ≠ k → Δ ≤ |d j-d k|) :
    (∀ B : ℝ, 0 ≤ B → (∀ j ∈ A, d j ≤ B) → (A.card:ℝ)*Δ ≤ B) ∧
      (∑ j ∈ A, 1 / d j) ≤ (harmonic A.card:ℝ)/Δ := by
  induction A using induction_on_max_value d with
  | empty => simp
  | insert j A hj hmax ih =>
    have hmem (k : ι) (hk : k ∈ A) : k ∈ insert j A := mem_insert_of_mem hk
    have hj' : j ∈ insert j A := mem_insert_self ..
    obtain ⟨hcard,hsum⟩ := ih (fun k hk => hmin k (hmem k hk))
      (fun k hk l hl => hgap k (hmem k hk) l (hmem l hl))
    have hnext : ((A.card:ℝ)+1)*Δ ≤ d j := by
      have hh := hcard (d j - Δ) (sub_nonneg.mpr (hmin j hj')) (fun k hk => by
        have h := hgap j hj' k (hmem k hk) (fun h => hj (h ▸ hk))
        rw [abs_of_nonneg (sub_nonneg.mpr (hmax k hk))] at h
        linarith)
      linarith
    rw [card_insert_of_notMem hj, Nat.cast_succ]
    refine ⟨fun B _ hB => hnext.trans (hB _ hj'), ?_⟩
    rw [sum_insert hj, harmonic_succ]
    push_cast
    have hpos : 0 < (A.card:ℝ)+1 := by positivity
    calc
      _ ≤ 1 / (((A.card:ℝ)+1)*Δ) + (harmonic A.card:ℝ)/Δ :=
        add_le_add (one_div_le_one_div_of_le (mul_pos hpos hΔ) hnext) hsum
      _ = _ := by rw [← div_div]; ring

/-- The reciprocal gaps on either side of a given frequency each sum to at most
the harmonic number of the size of the frequency set, divided by the separation. -/
theorem height_gap_row_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ i ∈ S, ∀ j ∈ S, i≠j → Δ ≤ |w i-w j|)
    {i : ι} (hi : i ∈ S) :
    (∑ j ∈ S.erase i, 1 / |w i-w j|) ≤ 2*(1+Real.log S.card)/Δ := by
  classical
  let A := S.erase i
  let d := fun j => |w i-w j|
  let pos := fun j => w i ≤ w j
  have hside (B : Finset ι) (hB : B ⊆ A)
      (hdir : (∀ j ∈ B, w i ≤ w j) ∨ (∀ j ∈ B, w j ≤ w i)) :
      (∑ j ∈ B, 1 / d j) ≤ (1+Real.log S.card)/Δ := by
    have hmem (j : ι) (hj : j ∈ B) := mem_erase.mp (hB hj)
    have hmin (j : ι) (hj : j ∈ B) : Δ ≤ d j :=
      hgap i hi j (hmem j hj).2 (hmem j hj).1.symm
    have hd (j : ι) (hj : j ∈ B) (k : ι) (hk : k ∈ B) : |d j-d k| = |w j-w k| := by
      dsimp only [d]
      rcases hdir with hr | hl
      · rw [abs_of_nonpos (sub_nonpos.mpr (hr j hj)), abs_of_nonpos (sub_nonpos.mpr (hr k hk))]
        congr 1
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (hl j hj)), abs_of_nonneg (sub_nonneg.mpr (hl k hk))]
        rw [show w i - w j - (w i-w k) = w k-w j by ring, abs_sub_comm]
    have hh := (one_side B d hΔ hmin (fun j hj k hk hne =>
      (hgap j (hmem j hj).2 k (hmem k hk).2 hne).trans_eq (hd j hj k hk).symm)).2
    apply hh.trans
    apply div_le_div_of_nonneg_right _ hΔ.le
    calc
      _ ≤ (harmonic S.card:ℝ) := by
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        apply sum_le_sum_of_subset_of_nonneg (range_mono (card_le_card (hB.trans (erase_subset ..))))
        intro j _ _
        positivity
      _ ≤ _ := harmonic_le_one_add_log _
  have hp := hside (A.filter pos) (filter_subset ..) (Or.inl fun j hj => (mem_filter.mp hj).2)
  have hn := hside (A.filter (fun j => ¬pos j)) (filter_subset ..)
    (Or.inr fun j hj => (lt_of_not_ge (mem_filter.mp hj).2).le)
  change (∑ j ∈ A, 1 / d j) ≤ _
  rw [← sum_filter_add_sum_filter_not A pos]
  exact (add_le_add hp hn).trans_eq (by ring)

theorem height_gap_full_row_le {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ i ∈ S, ∀ j ∈ S, i≠j → Δ ≤ |w i-w j|)
    {i : ι} (hi : i ∈ S) :
    (∑ j ∈ S, 1 / |w i-w j|) ≤ 2*(1+Real.log S.card)/Δ := by
  classical
  rw [← sum_erase_add S _ hi]
  simpa using height_gap_row_le S w hΔ hgap hi

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.height_gap_row_le
#print axioms LiLiuRemoteSelberg.height_gap_full_row_le

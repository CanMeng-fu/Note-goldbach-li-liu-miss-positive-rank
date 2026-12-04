import BulkMaskCoefficient
import BulkFrozenMass

noncomputable section
open Finset Filter MeasureTheory GoldbachMajorArc BulkCircle LiLiuPositiveRank
open scoped Topology
namespace LiLiuBulkMass

def smallSet (x : ℕ) : Finset ℕ :=
  (target x).filter (fun n => rep x n ≤ (length x:ℝ)/576)

def frozenSmall (n : ℕ) : Prop :=
  Even n ∧ trueCentralMass n ≤ (∫ t, mirrorProfile t^2) * singularSeries n /
    (32*(max 1 ⌊(Real.log n)^2⌋₊ : ℕ))

def minorCoefficient (x M n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (GoldbachBlockGeometry.arcs (cut x) (length x))ᶜ.indicator
    (integrand (start x M) (length x) n) t

private lemma window_geometry' {x M : ℕ} (hx : 100≤x) (hsmall : 100*block x≤x)
    (hJ : ((Ico (M-block x) M) ∩ smallSet x).Nonempty) :
    0<start x M ∧ start x M+length x+1≤x ∧ x≤4*start x M ∧
    (∀ k : ℕ, start x M<k → k ≤ start x M+length x+1 → k∈band x) ∧
    ∀ n∈(Ico (M-block x) M) ∩ smallSet x, ∃ m : ℕ, n=m+2*(start x M+1) ∧
      m≤length x ∧ length x-m≤block x+1 := by
  obtain ⟨v,hv⟩ := hJ
  obtain ⟨hi,hh⟩ := mem_inter.mp hv
  have hvI := mem_Ico.mp hi
  have hvT := mem_filter.mp (mem_filter.mp hh).1
  dsimp [start,length] at *
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro k h1 h2
    simp only [band,mem_filter,mem_range]; omega
  · intro n hn
    have hIn := mem_Ico.mp (mem_inter.mp hn).1
    refine ⟨n-2*((M-x/32+1)/2-1+1),?_,?_,?_⟩ <;> omega

/-- The same minor arc must have a large *negative* real coefficient at
each small-mass target in a common block. -/
theorem block_obstruction :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ,
      let T := Ico (M-block x) M ∩ smallSet x
      (∀ n ∈ T, (minorCoefficient x M n).re ≤ -(length x:ℝ)/576) ∧
      ((T.card:ℝ)*((length x:ℝ)/576)^2 ≤
        (((2:ℝ)^32*x/(Real.log x)^31)^2)*(((x:ℝ)+1)*(Real.log x)^2)) := by
  filter_upwards [eventually_grid,eventually_major 78 (by decide),minor_window,
    eventually_ge_atTop (100:ℕ)] with x hgrid hmaj hmin hx100
  intro M T
  by_cases ht : T.Nonempty
  · obtain ⟨_,_,hsmall,_,hxD,hsep,hshort⟩ := grid_bounds x hgrid
    obtain ⟨hl,hux,hxL,win,freq⟩ := window_geometry' hx100 hsmall ht
    let L := start x M
    let D := length x
    let A := GoldbachBlockGeometry.arcs (cut x) D
    have hA : MeasurableSet A := GoldbachEstermann.measurable_block_arcs _ _
    have hD : 0<D := by dsimp [D,length]; omega
    have hDL : D≤L := by dsimp [D,L,length,start] at *; omega
    have hneg (n : ℕ) (hn : n ∈ T) : (minorCoefficient x M n).re ≤ -(D:ℝ)/576 := by
      obtain ⟨m,heq,hmd,hdm⟩ := freq n hn
      have he := (mem_filter.mp (mem_filter.mp (mem_inter.mp hn).2).1).2.1
      have hmd' : (D:ℝ) ≤ (block x:ℝ)+1+m := by exact_mod_cast (show D ≤ block x+1+m by omega)
      have hmajor : (D:ℝ)/288 ≤ (∫ t in (0:ℝ)..1, A.indicator (integrand L D n) t).re :=
        hmaj L D n m hxD hl hux heq he hmd hsep
          ((mul_le_mul_of_nonneg_left (by linarith only [hmd'] : (D:ℝ)-m≤block x+1) (by positivity)).trans hshort)
      have hcont : Continuous (integrand L D n) := by unfold integrand S primeSum phase; fun_prop
      have hsplit := congrArg Complex.re
        (WindowBessel.ExceptionalCoefficients.indicator_integral_split hA (hcont.intervalIntegrable 0 1))
      rw [Complex.add_re] at hsplit
      have hfull := mask_coefficient_le (n := n) hux win
      have hrep := (mem_filter.mp (mem_inter.mp hn).2).2
      change rep x n ≤ (D:ℝ)/576 at hrep
      change (∫ t in (0:ℝ)..1, Aᶜ.indicator (integrand L D n) t).re ≤ _
      linarith only [hmajor, hsplit, hfull, hrep]
    refine ⟨hneg,?_⟩
    let U := (2:ℝ)^32*x/(Real.log x)^31
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hminor := hmin L D hxL hD hDL hux
    have hmoment : (∑ n ∈ range M, ‖minorCoefficient x M n‖^2) ≤
        U^2*∑ k ∈ range (x+1), (ww L D k)^2 := by
      change (∑ n ∈ range M, ‖∫ t in (0:ℝ)..1, Aᶜ.indicator (integrand L D n) t‖^2) ≤ _
      unfold integrand
      simp_rw [as_mask x L D hux] at hminor ⊢
      exact WindowBessel.minorFourthMoment x M (ww L D) A U hA hU hminor
    have hsub : T ⊆ range M := fun n hn => mem_range.mpr (mem_Ico.mp (mem_inter.mp hn).1).2
    calc
      _ = ∑ _n ∈ T, ((D:ℝ)/576)^2 := by simp [D]
      _ ≤ ∑ n ∈ T, ‖minorCoefficient x M n‖^2 := by
        apply sum_le_sum
        intro n hn
        apply pow_le_pow_left₀ (by positivity)
        linarith only [hneg n hn,(abs_le.mp (Complex.abs_re_le_norm (minorCoefficient x M n))).1]
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)).trans
        (hmoment.trans (mul_le_mul_of_nonneg_left (mask_energy x L D) (sq_nonneg _)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    simp only [notMem_empty,IsEmpty.forall_iff,implies_true,true_and,card_empty,
      Nat.cast_zero,zero_mul]
    positivity

theorem frozen_in_smallSet :
    ∀ᶠ x : ℕ in atTop, ∀ n ∈ target x, frozenSmall n → n ∈ smallSet x := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (eventually_frozen_threshold 73728 (by norm_num))
  filter_upwards [eventually_grid,eventually_ge_atTop (max n₀ 100)] with x hg hx
  intro n ht hf
  obtain ⟨_,_,_,_,hD,_,_⟩ := grid_bounds x hg
  have hb := (mem_filter.mp ht).2
  have hn : n₀ ≤ n := by omega
  have hnx : (n:ℝ) ≤ 2*x := by exact_mod_cast (show n≤2*x by omega)
  have hd : (x:ℝ) ≤ 64*length x := by exact_mod_cast hD
  apply mem_filter.mpr ⟨ht,?_⟩
  have hc : trueCentralMass n ≤ 1/73728 := hf.2.trans (hn₀ n hn)
  have hrep := (rep_le_true_mass (show 100≤x by omega) ht).trans
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n))
  linarith only [hrep,hnx,hd]

end LiLiuBulkMass

#print axioms LiLiuBulkMass.block_obstruction
#print axioms LiLiuBulkMass.frozen_in_smallSet

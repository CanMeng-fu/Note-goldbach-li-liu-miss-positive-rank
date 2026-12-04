import RemoteExclusiveCellPrimes

noncomputable section
open Finset Filter

namespace LiLiuRemoteSelberg

def cellIndicatorRow (N : ℕ) (I : Finset ℕ) (b : ℕ→ℂ) (a : ℕ) : ℂ :=
  ∑ j∈I, ((if a∈cellPlus N j then b j else 0)-(if a∈cellMinus N j then b j else 0))

theorem exclusive_cell_row_eq {N j a : ℕ} {I : Finset ℕ} (hj : j∈I) (ha : a∈exclusiveCellResidues N I j)
    (b : ℕ→ℂ) : cellIndicatorRow N I b a=b j := by
  obtain ⟨hp,hm,hs⟩ := exclusive_cell_spec ha
  unfold cellIndicatorRow
  rw [sum_eq_single j]
  · simp [hp,hm j hj]
  · intro k hk hne
    simp [hm k hk,hs k hk hne.symm]
  · exact fun h => (h hj).elim

/-- Any complex combination of the signed prime indicators from a sparse
family of conductor intervals has a quantitative positive Gram lower bound.
The cell indices may range all the way to N^(1/3). -/
theorem eventually_sparse_cell_gram {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ I : Finset ℕ, (∀ j∈I, 1≤j ∧ j^3≤N) →
      65824*(I.card:ℝ)*(Real.log N)^η≤Real.log N → ∀ b : ℕ→ℂ,
        ((N:ℝ)/(8*Real.log N))*(∑ j∈I,‖b j‖^2) ≤
          ∑ a∈range N,‖cellIndicatorRow N I b a‖^2 := by
  filter_upwards [eventually_exclusive_cell_supply hη] with N h
  intro he I hI hs b
  let E := exclusiveCellResidues N I
  have hd : Set.PairwiseDisjoint (I:Set ℕ) E := by
    intro j hj k hk hne
    apply disjoint_left.mpr
    intro a ha hka
    exact (exclusive_cell_spec ha).2.2 k hk hne (exclusive_cell_spec hka).1
  have hsub : I.biUnion E ⊆ range N := by
    intro a ha
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp (exclusive_cell_spec hj).1).1
  rw [mul_sum]
  calc
    _ ≤ ∑ j∈I,((E j).card:ℝ)*‖b j‖^2 := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (h he I hI hs j hj) (sq_nonneg _)
    _ = ∑ a∈I.biUnion E,‖cellIndicatorRow N I b a‖^2 := by
      rw [sum_biUnion hd]
      apply sum_congr rfl fun j hj => ?_
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_congr rfl fun a ha => by rw [exclusive_cell_row_eq hj ha b]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.exclusive_cell_row_eq
#print axioms LiLiuRemoteSelberg.eventually_sparse_cell_gram

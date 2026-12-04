import RemoteSparseCellGram

noncomputable section
open Finset Filter

namespace LiLiuRemoteSelberg

private theorem plus_reflected {N a : ℕ} (ha : 0<a) (han : a<N) (j : ℕ) :
    N-a∈cellPlus N j ↔ a∈cellMinus N j := by
  have he : j*N+(N-a)=(j+1)*N-a := by rw [Nat.add_one_mul]; omega
  simp only [cellPlus,cellMinus,mem_filter,mem_range,han,show N-a<N by omega,he,true_and]

private theorem minus_reflected {N a : ℕ} (ha : 0<a) (han : a<N) (j : ℕ) :
    N-a∈cellMinus N j ↔ a∈cellPlus N j := by
  have h := (plus_reflected (by omega : 0<N-a) (by omega : N-a<N) j).symm
  rwa [Nat.sub_sub_self han.le] at h

theorem exclusive_cell_two_sided {N : ℕ} (he : Even N) (hn : 4≤N) (I : Finset ℕ) (b : ℕ→ℂ) :
    2*(∑ j∈I,((exclusiveCellResidues N I j).card:ℝ)*‖b j‖^2) ≤
      ∑ a∈range N,‖cellIndicatorRow N I b a‖^2 := by
  let E := exclusiveCellResidues N I
  let S := I.biUnion E
  let R (a : ℕ) := N-a
  let F (a : ℕ) := ‖cellIndicatorRow N I b a‖^2
  have hnpr : ¬N.Prime := fun hp => by rcases (Nat.dvd_prime hp).mp he.two_dvd with h|h <;> omega
  have hsub {a : ℕ} (ha : a∈S) : 0<a ∧ a<N := by
    obtain ⟨j,hj,haj⟩ := mem_biUnion.mp ha
    obtain ⟨han,hpr⟩ := mem_filter.mp (exclusive_cell_spec haj).1
    refine ⟨?_,mem_range.mp han⟩
    by_contra! hz
    have hz' : a=0 := by omega
    rw [hz',add_zero] at hpr
    by_cases hj' : j=1
    · exact hnpr (by simpa [hj'] using hpr)
    · exact Nat.not_prime_mul hj' (by omega) hpr
  have hdis : Disjoint S (S.image R) := by
    apply disjoint_left.mpr
    intro a ha har
    obtain ⟨q,hq,rfl⟩ := mem_image.mp har
    obtain ⟨j,hj,hqj⟩ := mem_biUnion.mp hq
    obtain ⟨k,hk,hak⟩ := mem_biUnion.mp ha
    have hneg := (plus_reflected (hsub hq).1 (hsub hq).2 k).mp (exclusive_cell_spec hak).1
    exact (exclusive_cell_spec hqj).2.1 k hk hneg
  have hinj : Set.InjOn R (S:Set ℕ) := by
    intro a ha b hb hab
    have := (hsub ha).2
    have := (hsub hb).2
    change N-a=N-b at hab
    omega
  have hF {a : ℕ} (ha : a∈S) : F (R a)=F a := by
    have hrow : cellIndicatorRow N I b (R a) = -cellIndicatorRow N I b a := by
      simp only [cellIndicatorRow,←sum_neg_distrib]
      apply sum_congr rfl fun j _ => ?_
      rw [show R a=N-a by rfl]
      simp only [plus_reflected (hsub ha).1 (hsub ha).2,minus_reflected (hsub ha).1 (hsub ha).2,neg_sub]
    simp only [F,hrow,norm_neg]
  have htotal : 2*(∑ a∈S,F a) ≤ ∑ a∈range N,F a := by
    have hsubset : S ∪ S.image R ⊆ range N := by
      intro a ha
      rcases mem_union.mp ha with ha|ha
      · exact mem_range.mpr (hsub ha).2
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (by dsimp only [R]; have := (hsub hq).1; omega)
    calc
      _ = ∑ a∈S ∪ S.image R,F a := by
        rw [sum_union hdis,sum_image hinj,sum_congr rfl (fun a ha => hF ha)]
        ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset fun _ _ _ => sq_nonneg _
  have hpair : Set.PairwiseDisjoint (I:Set ℕ) E := by
    intro j hj k hk hne
    exact disjoint_left.mpr fun a ha hka => (exclusive_cell_spec ha).2.2 k hk hne (exclusive_cell_spec hka).1
  have hid : (∑ a∈S,F a)=∑ j∈I,((E j).card:ℝ)*‖b j‖^2 := by
    rw [show S=I.biUnion E by rfl,sum_biUnion hpair]
    apply sum_congr rfl fun j hj => ?_
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun a ha => by dsimp only [F]; rw [exclusive_cell_row_eq hj ha b]
  rwa [hid] at htotal

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.exclusive_cell_two_sided

import RemoteSparseCellGram
import RemoteShellHybridNorm

noncomputable section
open Finset ConditionalGoldbach LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

def selectedCellPrimes (N : ℕ) (I : Finset ℕ) : Finset ℕ :=
  I.biUnion fun j => shellIntervalPrimes N j 1

theorem selected_cell_mem {N j a : ℕ} (ha : a<N) (I : Finset ℕ) :
    j*N+a∈selectedCellPrimes N I ↔ j∈I ∧ (j*N+a).Prime := by
  constructor
  · intro hp
    obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hb,hp⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hb
    have hN : 0<N := by omega
    have hj : (j*N+a)/N=j := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ hN,Nat.div_eq_of_lt ha,zero_add]
    have he : j=k := by
      have h₁ := (Nat.le_div_iff_mul_le hN).mpr hlo
      have h₂ := (Nat.div_lt_iff_lt_mul hN).mpr hhi
      omega
    exact ⟨he ▸ hk,hp⟩
  · rintro ⟨hj,hp⟩
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right ..,by rw [Nat.add_one_mul]; omega⟩,hp⟩⟩

theorem cell_signed_sample_row {N : ℕ} [NeZero N] (hN : 4≤N) (I : Finset ℕ)
    (hI : ∀ j∈I,j≤N) (b : ℕ→ℂ) (u : (ZMod N)ˣ) :
    signedResidueRow N (selectedCellPrimes N I) (fun p => b (p/N)) u =
      cellIndicatorRow N I b (u:ZMod N).val := by
  have hNp : 0<N := by omega
  have : Fact (1<N) := ⟨by omega⟩
  have hu : (u:ZMod N)≠0 := Units.ne_zero u
  let a := (u:ZMod N).val
  let a' := (-(u:ZMod N)).val
  have ha : a<N := ZMod.val_lt _
  have ha' : a'<N := ZMod.val_lt _
  have hminus : a'=N-a := by simp only [a',a,ZMod.neg_val,ite_eq_right hu]
  have hb (j : ℕ) : j*N+a'=(j+1)*N-a := by rw [hminus,Nat.add_one_mul]; omega
  let S := selectedCellPrimes N I
  have hbound (p : ℕ) (hp : p∈S) : 0≤p/N ∧ p/N≤N := by
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp (mem_filter.mp hp).1
    have h := (Nat.div_lt_iff_lt_mul hNp).mpr hhi
    exact ⟨Nat.zero_le _,(show p/N≤j by omega).trans (hI j hj)⟩
  have hrow := shell_signed_indicator_sum S hbound (fun n => b (n/N)) u
  simp only [Nat.mul_div_cancel _ hNp] at hrow
  rw [hrow]
  change (∑ j∈Icc 0 N, ((if j*N+a∈S then b j else 0)-(if j*N+a'∈S then b j else 0)))=_
  let P (j : ℕ) := (if j*N+a∈S then b j else 0)-(if j*N+a'∈S then b j else 0)
  have hsub : I⊆Icc 0 N := fun j hj => mem_Icc.mpr ⟨Nat.zero_le _,hI j hj⟩
  have hp (j : ℕ) : j*N+a∈S ↔ j∈I ∧ (j*N+a).Prime := selected_cell_mem ha I
  have hm (j : ℕ) : j*N+a'∈S ↔ j∈I ∧ ((j+1)*N-a).Prime := by rw [selected_cell_mem ha',hb]
  have he : (∑ j∈I,P j)=∑ j∈Icc 0 N,P j := sum_subset hsub (fun j _ hj => by simp [P,hp,hm,hj])
  change (∑ j∈Icc 0 N,P j)=_
  rw [←he]
  apply sum_congr rfl fun j hj => ?_
  change P j = (if a∈cellPlus N j then b j else 0)-(if a∈cellMinus N j then b j else 0)
  simp only [P,hp,hm,hj,true_and,cellPlus,cellMinus,mem_filter,mem_range,ha,true_and]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.selected_cell_mem
#print axioms LiLiuRemoteSelberg.cell_signed_sample_row

import RemoteLowPairMass

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def shiftPartner (d n : ℕ) (add : Bool) := if add then n+d else d-n

def shiftCell (N H i q : ℕ) (b : Bool) : Finset ℕ :=
  (Ico (i*N) (i*N+N)).filter fun n =>
    let m := shiftPartner (q*N) n b
    n < m ∧ m ≤ H*N ∧ q*N ≤ 2*m

private def shiftIndex (N n m : ℕ) : ℕ × Bool :=
  if m%N=n%N then ((m-n)/N,true) else ((m+n)/N,false)

private theorem recover_shift {N H n m : ℕ} (hN : 0<N) (hm : m∈lowPartners N H n) :
    let t := shiftIndex N n m
    t.1 ∈ Icc 1 (2*H) ∧ shiftPartner (t.1*N) n t.2 = m ∧ t.1*N ≤ 2*m := by
  obtain ⟨hi,hs⟩ := mem_filter.mp hm
  obtain ⟨hlt,hmax⟩ := mem_Ioc.mp hi
  by_cases he : m%N=n%N
  · simp only [shiftIndex,ite_eq_left he,shiftPartner,ite_true]
    have hd := (show n ≡ m [MOD N] from he.symm).dvd'
    have hh : (m-n)/N*N=m-n := by rw [Nat.mul_comm, Nat.mul_div_cancel' hd]
    have hq : 1≤(m-n)/N := by
      apply Nat.pos_of_ne_zero
      intro hh0
      rw [hh0,zero_mul] at hh
      omega
    have htop : (m-n)/N ≤ 2*H := by
      apply Nat.le_of_mul_le_mul_right _ hN
      rw [hh]
      linarith only [Nat.sub_le m n,hmax,Nat.zero_le (H*N)]
    exact ⟨mem_Icc.mpr ⟨hq,htop⟩,by omega,by omega⟩
  · simp only [shiftIndex,ite_eq_right he,shiftPartner,Bool.false_eq_true,ite_false]
    have hd := Nat.dvd_of_mod_eq_zero (hs.resolve_left he)
    have hh : (m+n)/N*N=m+n := by rw [Nat.mul_comm, Nat.mul_div_cancel' hd]
    have hq : 1≤(m+n)/N := by
      apply Nat.pos_of_ne_zero
      intro hh0
      rw [hh0,zero_mul] at hh
      omega
    have htop : (m+n)/N ≤ 2*H := by
      apply Nat.le_of_mul_le_mul_right _ hN
      rw [hh]
      linarith only [hlt,hmax]
    exact ⟨mem_Icc.mpr ⟨hq,htop⟩,by omega,by omega⟩

/-- Every ordered lower/upper pair of equal or opposite residues is covered
by a positive shift and one of the two sieve windows. -/
theorem shift_cover_summation {N H : ℕ} (hN : 0<N) (f : ℕ → ℕ → ℝ)
    (hf : ∀ n m, 0 ≤ f n m) :
    (∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, f n m) ≤
      ∑ i ∈ range (H+1), ∑ q ∈ Icc 1 (2*H), ∑ b : Bool,
        ∑ n ∈ shiftCell N H i q b, f n (shiftPartner (q*N) n b) := by
  classical
  let A := Icc 1 (H*N)
  let S := Icc 1 (2*H)
  let P (n q : ℕ) (b : Bool) :=
    let m := shiftPartner (q*N) n b
    n < m ∧ m ≤ H*N ∧ q*N ≤ 2*m
  let v (n : ℕ) (t : ℕ × Bool) := if P n t.1 t.2 then f n (shiftPartner (t.1*N) n t.2) else 0
  have hrow (n : ℕ) : (∑ m ∈ lowPartners N H n, f n m) ≤ ∑ q ∈ S, ∑ b : Bool, v n (q,b) := by
    rw [← Finset.sum_product]
    apply sum_le_sum_of_injOn (shiftIndex N n)
    · intro m hm m' hm' heq
      have e := (recover_shift hN hm).2.1
      have e' := (recover_shift hN hm').2.1
      rw [← heq] at e'
      exact e.symm.trans e'
    · intro t ht
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      exact mem_product.mpr ⟨(recover_shift hN hm).1,mem_univ _⟩
    · intro m hm
      obtain ⟨_,hshift,hbound⟩ := recover_shift hN hm
      have hmem := mem_Ioc.mp (mem_filter.mp hm).1
      dsimp [v,P]
      rw [hshift,ite_eq_left ⟨hmem.1,hmem.2,hbound⟩]
    · intro t _ _
      dsimp only [v]
      split <;> first | exact hf .. | exact le_rfl
  let a (n : ℕ) := n/N
  have ha (n : ℕ) (hn : n∈A) : a n∈range (H+1) := by
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by simpa [mul_comm] using (mem_Icc.mp hn).2)))
  calc
    _ ≤ ∑ n ∈ A, ∑ q ∈ S, ∑ b : Bool, v n (q,b) := sum_le_sum fun n _ => hrow n
    _ = ∑ i ∈ range (H+1), ∑ n ∈ A with a n=i, ∑ q ∈ S, ∑ b : Bool, v n (q,b) :=
      (sum_fiberwise_of_maps_to ha _).symm
    _ ≤ _ := by
      apply sum_le_sum fun i _ => ?_
      rw [sum_comm]
      apply sum_le_sum fun q _ => ?_
      rw [sum_comm]
      apply sum_le_sum fun b _ => ?_
      simp only [v,sum_ite,Finset.sum_const_zero,add_zero]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hni,hp⟩ := mem_filter.mp hn
        obtain ⟨_,he⟩ := mem_filter.mp hni
        have hlo := Nat.div_mul_le_self n N
        have hhi := Nat.lt_mul_div_succ n hN
        change n/N=i at he
        rw [he] at hlo hhi
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo,by simpa [Nat.mul_add,mul_comm] using hhi⟩,hp⟩
      · exact fun n _ _ => hf .. 

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shift_cover_summation

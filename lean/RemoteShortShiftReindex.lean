import RemoteWeightedPairSplit

noncomputable section
open Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

private theorem reindex_supported_row (S J : Finset ℕ) (g : ℕ → ℂ) (u : ℕ → ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hsupp : ∀ q, q ∉ S → g q = 0)
    (hinj : Set.InjOn u (J : Set ℕ)) (hmem : ∀ q ∈ S, P q ↔ ∃ j ∈ J, u j = q) :
    (∑ q ∈ S, if P q then g q else 0) = ∑ j ∈ J, g (u j) := by
  classical
  have hfilter : S.filter P = (J.image u).filter (fun q => q ∈ S) := by
    ext q
    by_cases hq : q ∈ S <;> simp [hq, hmem, Finset.mem_image]
  rw [← sum_filter, hfilter]
  refine (sum_subset (filter_subset _ _) ?_).trans (sum_image hinj)
  intro q hq hnot
  exact hsupp q (fun h => hnot (mem_filter.mpr ⟨hq,h⟩))

theorem short_shift_reindex {M N p : ℕ} (hN : 4 ≤ N) (hp : 0 < p) (hshort : 2*p < N)
    (hcop : p.Coprime N) (g : ℕ → ℂ) (hsupp : ∀ q, q ∉ Icc 1 M → g q = 0) :
    (∑ q ∈ Icc 1 M, if q ≠ p then residueSign N p q * g q else 0) =
      ∑ j ∈ Icc 1 (M+1), (g (j*N+p) - g (j*N-p)) := by
  classical
  let S := Icc 1 M
  let J := Icc 1 (M+1)
  let plus (q : ℕ) := q ≠ p ∧ (p : ZMod N) = q
  let minus (q : ℕ) := q ≠ p ∧ (p : ZMod N) = -(q : ZMod N)
  have hNp : 0 < N := by omega
  have hpN : p < N := by omega
  have hbase (j : ℕ) (hj : j ∈ J) : N ≤ j*N := by
    have hh := Nat.mul_le_mul_right N (mem_Icc.mp hj).1
    simpa only [one_mul] using hh
  have hinj : Function.Injective (fun j : ℕ => j*N) :=
    fun _ _ hh => Nat.eq_of_mul_eq_mul_right hNp hh
  have hplus : (∑ q ∈ S, if plus q then g q else 0) = ∑ j ∈ J, g (j*N+p) := by
    apply reindex_supported_row _ _ _ _ _ hsupp
    · intro a _ b _ hab
      exact hinj (Nat.add_right_cancel hab)
    · intro q hq
      constructor
      · rintro ⟨hne,heq⟩
        have hmod : q % N = p :=
          ((ZMod.natCast_eq_natCast_iff' _ _ _).mp heq).symm.trans (Nat.mod_eq_of_lt hpN)
        have he : q/N*N+p = q := by simpa [hmod, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div q N
        have hpos : 1 ≤ q/N := by
          apply Nat.pos_of_ne_zero
          intro hz
          simp [hz] at he
          exact hne he.symm
        exact ⟨q/N, mem_Icc.mpr ⟨hpos, (Nat.div_le_self q N).trans (by have := (mem_Icc.mp hq).2; omega)⟩, he⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨by have := hbase j hj; omega, by simp⟩
  have hminus : (∑ q ∈ S, if minus q then g q else 0) = ∑ j ∈ J, g (j*N-p) := by
    apply reindex_supported_row _ _ _ _ _ hsupp
    · intro a ha b hb hab
      change a*N-p = b*N-p at hab
      have ha' := hbase a ha
      have hb' := hbase b hb
      apply hinj
      change a*N = b*N
      omega
    · intro q hq
      constructor
      · rintro ⟨_,heq⟩
        have hz : ((q+p : ℕ) : ZMod N) = 0 := by rw [Nat.cast_add,heq,add_neg_cancel]
        obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
        rw [Nat.mul_comm] at hj
        have hjpos : 1 ≤ j := by
          by_contra! h
          have : j = 0 := by omega
          simp [this] at hj
          omega
        have hub : j ≤ M+1 := by
          apply Nat.le_of_mul_le_mul_right _ hNp
          rw [← hj, Nat.add_mul, one_mul]
          have hqM := (mem_Icc.mp hq).2
          have hMM := Nat.mul_le_mul_left M (show 1 ≤ N by omega)
          simp only [Nat.mul_one] at hMM
          exact Nat.add_le_add (hqM.trans hMM) hpN.le
        exact ⟨j,mem_Icc.mpr ⟨hjpos,hub⟩,by omega⟩
      · rintro ⟨j,hj,rfl⟩
        have hjN := hbase j hj
        refine ⟨by omega, ?_⟩
        have ht : ((j*N-p+p : ℕ) : ZMod N) = 0 := by
          rw [Nat.sub_add_cancel (by omega)]
          simp
        rw [Nat.cast_add, add_comm] at ht
        exact eq_neg_of_add_eq_zero_left ht
  have hu := (ZMod.isUnit_iff_coprime p N).mpr hcop
  have hrow (q : ℕ) : (if q ≠ p then residueSign N p q * g q else 0) =
      (if plus q then g q else 0) - (if minus q then g q else 0) := by
    by_cases hqp : q = p
    · simp [hqp,plus,minus]
    have hcop' (hc : ¬q.Coprime N) : (p : ZMod N) ≠ q ∧ (p : ZMod N) ≠ -(q : ZMod N) := by
      constructor
      · intro he
        exact hc ((ZMod.isUnit_iff_coprime q N).mp (he ▸ hu))
      · intro he
        have hm : IsUnit (-(q : ZMod N)) := he ▸ hu
        exact hc ((ZMod.isUnit_iff_coprime q N).mp (by simpa using hm.neg))
    by_cases hc : q.Coprime N
    · have hunit := Nat.coprime_mul_iff_left.mpr ⟨hcop,hc⟩
      simp only [residueSign, ite_eq_left hunit,
        plus, minus, hqp, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> ring
    · obtain ⟨hne, hne'⟩ := hcop' hc
      simp [residueSign,Nat.coprime_mul_iff_left,hc,plus,minus,hne,hne']
  simp_rw [hrow]
  calc
    _ = (∑ q ∈ S, if plus q then g q else 0) - (∑ q ∈ S, if minus q then g q else 0) :=
      sum_sub_distrib _ _
    _ = _ := by rw [hplus,hminus,←sum_sub_distrib]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_shift_reindex

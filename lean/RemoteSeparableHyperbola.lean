import RemoteSeparableMask

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

theorem separable_strict_cut {I J : Finset ℕ} {T : ℕ→ℕ→ℂ} {C : ℝ}
    (hc : SeparableBound I J T C) (w : ℕ) (a b : ℕ→ℕ)
    (ha : ∀ i∈I,a i<2^w) (hb : ∀ j∈J,b j<2^w) :
    ‖∑ i∈I,∑ j∈J,if a i<b j then T i j else 0‖≤(w:ℝ)*C := by
  induction w generalizing a b with
  | zero =>
    have hzero (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : ¬a i<b j := by
      have hw := hb j hj; simp only [pow_zero] at hw; omega
    have he : (∑ i∈I,∑ j∈J,if a i<b j then T i j else 0)=0 :=
      sum_eq_zero (fun i hi => sum_eq_zero fun j hj => by simp [hzero i hi j hj])
    simp [he]
  | succ w ih =>
    let A (i : ℕ) := a i/2
    let B (j : ℕ) := b j/2
    have hA (i : ℕ) (hi : i∈I) : A i<2^w := by
      have h := ha i hi; rw [pow_succ] at h; dsimp only [A]; omega
    have hB (j : ℕ) (hj : j∈J) : B j<2^w := by
      have h := hb j hj; rw [pow_succ] at h; dsimp only [B]; omega
    let Q := 2^w
    haveI : NeZero Q := ⟨(pow_pos (by decide : 0<2) w).ne'⟩
    let a₀ (i : ℕ) : ℂ := if a i%2=0 then 1 else 0
    let b₁ (j : ℕ) : ℂ := if b j%2=1 then 1 else 0
    have he := equal_label_bound (Q:=Q) hc (fun i => (A i:ZMod Q)) (fun j => (B j:ZMod Q)) a₀ b₁
      (fun i _ => by dsimp [a₀]; split_ifs <;> simp) (fun j _ => by dsimp [b₁]; split_ifs <;> simp)
    have hcast (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) :
        ((A i:ZMod Q)=(B j:ZMod Q)) ↔ A i=B j := by
      constructor
      · intro h
        simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show A i<Q from hA i hi),Nat.mod_eq_of_lt (show B j<Q from hB j hj)] using congrArg ZMod.val h
      · exact fun h => congrArg (fun x : ℕ => (x:ZMod Q)) h
    have hstep (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) :
        (if a i<b j then T i j else 0) =
          (if A i<B j then T i j else 0) +
            (if (A i:ZMod Q)=(B j:ZMod Q) then T i j*a₀ i*b₁ j else 0) := by
      simp only [hcast i hi j hj,A,B,a₀,b₁]
      split_ifs <;> first | omega | simp_all
    have hsum := sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => hstep i hi j hj))
    simp only [sum_add_distrib] at hsum
    rw [hsum]
    exact (norm_add_le ..).trans ((add_le_add (ih A B hA hB) he).trans_eq (by push_cast; ring))

/-- A sharp product ceiling costs at most one uniform rectangular
estimate per binary digit of its cutoff. -/
theorem separable_product_cut {I J : Finset ℕ} {T : ℕ→ℕ→ℂ} {C : ℝ}
    (hc : SeparableBound I J T C) (w m : ℕ) (hm : m+1<2^w) (hI : ∀ i∈I,i<2^w) (hJ : ∀ j∈J,0<j) :
    ‖∑ i ∈ I, ∑ j ∈ J, (if i * j ≤ m then T i j else 0)‖ ≤ (w:ℝ)*C := by
  have he := separable_strict_cut hc w id (fun j => m/j+1) hI
    (fun j _ => (Nat.succ_le_succ (Nat.div_le_self m j)).trans_lt hm)
  have row (i : ℕ) (j : ℕ) (hj : j∈J) : i * j ≤ m ↔ i < m/j+1 :=
    (Nat.le_div_iff_mul_le (hJ j hj)).symm.trans (by omega)
  have hs : (∑ i∈I,∑ j∈J,(if i * j ≤ m then T i j else 0))=∑ i∈I,∑ j∈J,(if i < m/j+1 then T i j else 0) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => by simp only [row i j hj]
  rw [hs]; exact he

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.separable_strict_cut
#print axioms LiLiuRemoteSelberg.separable_product_cut

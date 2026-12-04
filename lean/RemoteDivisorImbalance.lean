import Mathlib

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

private def hit (d a j : ℕ) : ℝ := if j%d=a then 1 else 0

private theorem hit_prefix {d a : ℕ} (ha : a<d) (J : ℕ) :
    ∑ j∈range J,hit d a j = (J/d:ℕ)+(if a<J%d then 1 else 0 : ℝ) := by
  have hd : 0<d := by omega
  have periodic (k s : ℕ) : hit d a (k*d+s)=hit d a s := by simp [hit,Nat.add_mod]
  have segment (s : ℕ) (hs : s≤d) : (∑ j∈range s,hit d a j)=(if a<s then 1 else 0 : ℝ) := by
    calc
      _ = ∑ j∈range s,if j=a then (1:ℝ) else 0 := by
        apply sum_congr rfl fun j hj => ?_
        simp only [hit,Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hs)]
      _ = _ := by simp
  have blocks (k : ℕ) : (∑ j∈range (k*d),hit d a j)=(k:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,sum_range_add,ih]
      simp only [periodic,segment d le_rfl,if_pos ha,Nat.cast_succ]
  calc
    _ = (∑ j∈range ((J/d)*d),hit d a j)+∑ j∈range (J%d),hit d a ((J/d)*d+j) := by
      rw [←sum_range_add,Nat.div_add_mod']
    _ = _ := by simp only [blocks,periodic,segment _ (Nat.mod_lt _ hd).le]

def divisorFlag (d n : ℕ) : ℝ := if d∣n then 1 else 0

/-- On every prefix, the signed discrepancy of a single divisor test is
at most one, uniformly in the divisor, the conductor and the prefix length. -/
theorem reflected_divisor_prefix {N p d : ℕ} (hd : 0<d) (hp : p.Coprime N) (hshort : p<N) (J : ℕ) :
    |∑ j∈Icc 1 J,(divisorFlag d (j*N+p)-divisorFlag d (j*N-p))|≤1 := by
  haveI : NeZero d := ⟨hd.ne'⟩
  let g := N.gcd d
  by_cases hc : N.Coprime d
  · let u : (ZMod d)ˣ := ZMod.unitOfCoprime N hc
    let a : ZMod d := -(p:ZMod d)*↑(u⁻¹)
    let b : ZMod d := (p:ZMod d)*↑(u⁻¹)
    have hu : (u:ZMod d)=(N:ZMod d) := rfl
    have f (j : ℕ) (hj : 1≤j) :
        divisorFlag d (j*N+p)-divisorFlag d (j*N-p)=hit d a.val j-hit d b.val j := by
      have hpN : p≤j*N := hshort.le.trans (le_mul_of_one_le_left (Nat.zero_le _) hj)
      have test (c : ZMod d) : ((j:ZMod d)*(N:ZMod d)=c) ↔ j%d=(c*↑(u⁻¹)).val := by
        have he : (j:ZMod d)*(N:ZMod d)=c ↔ (j:ZMod d)=c*↑(u⁻¹) := by
          rw [←hu]; constructor
          · intro h; rw [←h,mul_assoc]; simp
          · intro h; rw [h,mul_assoc]; simp
        rw [he,←(ZMod.val_injective d).eq_iff,ZMod.val_natCast]
      have hplus : d∣j*N+p ↔ j%d=a.val := by
        rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,add_eq_zero_iff_eq_neg]
        exact test _
      have hminus : d∣j*N-p ↔ j%d=b.val := by
        rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hpN,Nat.cast_mul,sub_eq_zero]
        exact test _
      simp only [divisorFlag,hit,hplus,hminus]
    have hats : a.val<d := ZMod.val_lt _
    have hbt : b.val<d := ZMod.val_lt _
    have h0 : hit d a.val 0=hit d b.val 0 := by
      have hnot : a = -b := by dsimp [a,b]; ring
      have he : (0:ℕ)=a.val ↔ (0:ℕ)=b.val := by
        calc
          _ ↔ a.val=0 := eq_comm
          _ ↔ b.val=0 := by rw [ZMod.val_eq_zero,ZMod.val_eq_zero,hnot,neg_eq_zero]
          _ ↔ _ := eq_comm
      have hh : 0%d=a.val ↔ 0%d=b.val := by simpa only [Nat.zero_mod] using he
      unfold hit
      split_ifs <;> first | rfl | tauto
    have s : (∑ j∈Icc 1 J,(divisorFlag d (j*N+p)-divisorFlag d (j*N-p))) =
        (∑ j∈range (J+1),hit d a.val j)-(∑ j∈range (J+1),hit d b.val j) := by
      rw [←sum_sub_distrib,show range (J+1)=insert 0 (Icc 1 J) by ext n; simp; omega,
        sum_insert (by simp),h0,sub_self,zero_add]
      exact sum_congr rfl fun j hj => f j (mem_Icc.mp hj).1
    rw [s,hit_prefix hats,hit_prefix hbt]
    split_ifs <;> norm_num
  · have hgN : g∣N := Nat.gcd_dvd_left .. 
    have hgd : g∣d := Nat.gcd_dvd_right ..
    have hgp : ¬g∣p := fun h => hc (by
      change g=1
      exact Nat.eq_one_of_dvd_one (hp ▸ Nat.dvd_gcd h hgN))
    have hz (j : ℕ) (hj : 1≤j) : divisorFlag d (j*N+p)-divisorFlag d (j*N-p)=0 := by
      have hN : g∣j*N := hgN.mul_left _
      have h₁ : ¬d∣j*N+p := fun h => hgp ((Nat.dvd_add_right hN).mp (hgd.trans h))
      have h₂ : ¬d∣j*N-p := by
        intro h
        have hpN := hshort.le.trans (le_mul_of_one_le_left (Nat.zero_le _) hj)
        have ha : g∣j*N-p+p := (Nat.sub_add_cancel hpN).symm ▸ hN
        exact hgp ((Nat.dvd_add_right (hgd.trans h)).mp ha)
      simp [divisorFlag,h₁,h₂]
    rw [sum_eq_zero (fun j hj => hz j (mem_Icc.mp hj).1)]
    norm_num

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_divisor_prefix

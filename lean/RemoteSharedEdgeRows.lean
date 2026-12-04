import RemoteSharedPrimeEnergy
import RemoteEdgeOverlap

noncomputable section
open Finset ConditionalGoldbach LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def residueEdge {N : ℕ} (S : Finset ℕ) (u v : ℕ→ℂ) (p q : S) : ℂ :=
  if p=q then 0 else u p*conj (v q)*residueSign N p q

private theorem conj_residueSign (N n m : ℕ) : conj (residueSign N n m)=residueSign N n m := by
  unfold residueSign
  split_ifs <;> norm_num

private theorem residueSign_comm (N n m : ℕ) : residueSign N n m = residueSign N m n := by
  have h : (n:ZMod N)=-(m:ZMod N) ↔ (m:ZMod N)=-(n:ZMod N) := by
    constructor <;> intro he <;> rw [he,neg_neg]
  unfold residueSign
  simp only [Nat.mul_comm n m,(eq_comm : (n:ZMod N)=m ↔ (m:ZMod N)=n),h]

private theorem norm_residueSign_le (N n m : ℕ) : ‖residueSign N n m‖ ≤ 1 := by
  unfold residueSign
  split_ifs <;> norm_num

private theorem row_eq_erase {N : ℕ} (S : Finset ℕ) (u v : ℕ→ℂ) (p : S) :
    edgeRow (residueEdge (N:=N) S u v) p =
      u p*conj ((∑ q ∈ S, v q*residueSign N p q)-v p*residueSign N p p) := by
  classical
  rw [←Finset.sum_erase_add _ _ p.property,add_sub_cancel_right,map_sum,mul_sum]
  unfold edgeRow
  have hz : ∑ q ∈ S, (if p.val=q then (0:ℂ) else u p*conj (v q)*residueSign N p q) =
      ∑ q ∈ S.erase p.val, u p*conj (v q)*residueSign N p q := by
    rw [←Finset.sum_erase_add _ _ p.property,ite_eq_left rfl,add_zero]
    exact sum_congr rfl fun q hq => ite_eq_right (Ne.symm (mem_erase.mp hq).1)
  calc
    _ = ∑ q ∈ S, (if p.val=q then (0:ℂ) else u p*conj (v q)*residueSign N p q) := by
      simp only [residueEdge,Subtype.ext_iff]
      exact sum_coe_sort S (fun n : ℕ => if p.val=n then (0:ℂ) else u p*conj (v n)*residueSign N p n)
    _ = _ := by rw [hz]; simp only [map_mul,conj_residueSign,mul_assoc]

/-- The row sums of zero-diagonal directed edges are controlled by the
odd-character sample and the cost of a single deleted term per row. -/
theorem residueEdge_row_le {N : ℕ} [NeZero N] (he : Even N) (hn : 4≤N)
    (S : Finset ℕ) (u v : ℕ→ℂ) (hunit : ∀ n∈S, n.Coprime N)
    {δ : ℝ} (hcap : ∀ a : (ZMod N)ˣ,
      (∑ n ∈ S.filter (fun n : ℕ => (n:ZMod N)=a.val), ‖u n‖^2) ≤ δ) :
    (∑ p : S, ‖edgeRow (residueEdge (N:=N) S u v) p‖^2) ≤
      4*δ*‖oddSample (fun χ : Character N => ∑ m ∈ S, v m*χ m)‖^2+
      2*δ*(∑ m ∈ S, ‖v m‖^2) := by
  classical
  let R (n : ℕ) := ∑ m ∈ S, v m*residueSign N n m
  have hpoint (p : ℕ) (hp : p∈S) : ‖u p‖^2 ≤ δ := by
    let a := ZMod.unitOfCoprime p (hunit p hp)
    refine (single_le_sum (f:=fun n : ℕ => ‖u n‖^2) (fun _ _ => sq_nonneg _) ?_).trans (hcap a)
    exact mem_filter.mpr ⟨hp,(ZMod.coe_unitOfCoprime _ _).symm⟩
  have hb (p : S) : ‖edgeRow (residueEdge (N:=N) S u v) p‖^2 ≤
      2*(‖u p‖^2*‖R p‖^2)+2*δ*‖v p‖^2 := by
    rw [row_eq_erase,norm_mul,Complex.norm_conj,mul_pow]
    have hdiag : ‖v p*residueSign N p p‖ ≤ ‖v p‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_residueSign_le ..)
    have hd := (norm_sub_le (R p) (v p*residueSign N p p)).trans (add_le_add le_rfl hdiag)
    have hs := (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans
      (show (‖R p‖+‖v p‖)^2 ≤ 2*‖R p‖^2+2*‖v p‖^2 by nlinarith only [sq_nonneg (‖R p‖-‖v p‖)])
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg ‖u p‖),
      mul_le_mul_of_nonneg_right (hpoint p p.property) (sq_nonneg ‖v p‖)]
  have hrows := shared_prime_row_energy he hn S S u v hunit hcap
  change (∑ p ∈ S, ‖u p‖^2*‖R p‖^2) ≤ _ at hrows
  calc
    _ ≤ ∑ p : S, (2*(‖u p‖^2*‖R p‖^2)+2*δ*‖v p‖^2) := sum_le_sum fun p _ => hb p
    _ = 2*(∑ p ∈ S, ‖u p‖^2*‖R p‖^2)+2*δ*(∑ p ∈ S, ‖v p‖^2) := by
      simp only [sum_add_distrib,←mul_sum]
      rw [sum_coe_sort S (fun n => ‖u n‖^2*‖R n‖^2), sum_coe_sort S (fun n => ‖v n‖^2)]
    _ ≤ _ := by linarith only [hrows]

theorem residueEdge_col {N : ℕ} (S : Finset ℕ) (u v : ℕ→ℂ) (p : S) :
    edgeCol (residueEdge (N:=N) S u v) p = conj (edgeRow (residueEdge (N:=N) S v u) p) := by
  unfold edgeCol edgeRow
  rw [map_sum]
  apply sum_congr rfl fun q _ => ?_
  by_cases h : p=q
  · subst q; simp [residueEdge]
  · simp only [residueEdge,ite_eq_right h,ite_eq_right (Ne.symm h),map_mul,Complex.conj_conj,conj_residueSign]
    rw [residueSign_comm N q p]
    ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.residueEdge_row_le
#print axioms LiLiuRemoteSelberg.residueEdge_col


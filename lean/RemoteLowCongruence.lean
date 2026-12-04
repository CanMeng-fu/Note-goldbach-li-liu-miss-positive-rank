import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

open Finset

namespace LiLiuRemoteSelberg

def lowPartners (N H n : ℕ) : Finset ℕ :=
  (Finset.Ioc n (H*N)).filter fun m => m % N = n % N ∨ (m+n) % N = 0

private theorem class_card_le {N H n : ℕ} (hN : 0 < N) (P : ℕ → Prop) [DecidablePred P]
    (hc : ∀ a b, P a → P b → a % N = b % N) :
    ((Finset.Ioc n (H*N)).filter P).card ≤ H+1 := by
  let T := (Finset.Ioc n (H*N)).filter P
  have hm : Set.MapsTo (fun m : ℕ => m/N) (T : Set ℕ) (range (H+1) : Set ℕ) := by
    intro m h
    have hle := (mem_Ioc.mp (mem_filter.mp h).1).2
    have hq := Nat.div_le_div_right (c := N) hle
    rw [Nat.mul_div_cancel _ hN] at hq
    exact mem_range.mpr (Nat.lt_succ_of_le hq)
  have hi : (T : Set ℕ).InjOn (fun m => m/N) := by
    intro a ha b hb hq
    change a/N = b/N at hq
    have hz := hc a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
    calc
      a = a%N+N*(a/N) := (Nat.mod_add_div a N).symm
      _ = b%N+N*(b/N) := by rw [hz,hq]
      _ = b := Nat.mod_add_div b N
  simpa only [card_range] using card_le_card_of_injOn _ hm hi

/-- Both congruence classes have at most one representative per quotient. -/
theorem lowPartners_card_le {N H n : ℕ} (hN : 0 < N) :
    (lowPartners N H n).card ≤ 2*(H+1) := by
  let A := (Finset.Ioc n (H*N)).filter (fun m => m%N=n%N)
  let B := (Finset.Ioc n (H*N)).filter (fun m => (m+n)%N=0)
  have ha : A.card ≤ H+1 := class_card_le hN _ (fun a b ha hb => ha.trans hb.symm)
  have hb : B.card ≤ H+1 := by
    apply class_card_le hN
    intro a b ha hb
    exact Nat.ModEq.add_right_cancel' n (show (a+n) % N = (b+n) % N from ha.trans hb.symm)
  have hu : lowPartners N H n = A ∪ B := by
    ext m
    simp only [lowPartners,A,B,mem_filter,mem_union]
    tauto
  rw [hu]
  have h := card_union_le A B
  omega

/-- In either congruence, the positive difference or sum is at least N. -/
theorem modulus_le_twice_partner {N H n m : ℕ} (hm : m ∈ lowPartners N H n) : N ≤ 2*m := by
  obtain ⟨hi,hclass⟩ := mem_filter.mp hm
  have hlt := (mem_Ioc.mp hi).1
  rcases hclass with h | h
  · have hd := (show n ≡ m [MOD N] from h.symm).dvd'
    have hh := Nat.le_of_dvd (by omega : 0 < m-n) hd
    omega
  · have hh := Nat.le_of_dvd (by omega : 0 < m+n) (Nat.dvd_of_mod_eq_zero h)
    omega

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.lowPartners_card_le
#print axioms LiLiuRemoteSelberg.modulus_le_twice_partner

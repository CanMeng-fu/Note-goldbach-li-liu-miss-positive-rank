import RemoteDivisorImbalance
import RemotePrimeIndicatorVariation

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def siftFlag (E : Finset ℕ) (n : ℕ) : ℝ := if ∀ d∈E,¬d∣n then 1 else 0

def siftedComposite (E : Finset ℕ) (n : ℕ) : ℝ := if n.Prime then 0 else siftFlag E n

theorem sifted_split {n : ℕ} (E : Finset ℕ) (hE : ∀ d∈E,1<d ∧ d<n) :
    primeFlag n=siftFlag E n-siftedComposite E n := by
  by_cases hn : n.Prime
  · have hs : ∀ d∈E,¬d∣n := by
      intro d hd h
      rcases (Nat.dvd_prime hn).mp h with h₁|h₂ <;> have := hE d hd <;> omega
    simpa [primeFlag,siftFlag,siftedComposite,hn] using hs
  · simp [primeFlag,siftedComposite,hn]

private theorem sift_insert {d g : ℕ} (E : Finset ℕ) (n : ℕ) :
    divisorFlag g n*siftFlag (insert d E) n =
      divisorFlag g n*siftFlag E n-divisorFlag (Nat.lcm d g) n*siftFlag E n := by
  classical
  have hh : (∀ a∈insert d E,¬a∣n) ↔ ¬d∣n ∧ ∀ a∈E,¬a∣n := by simp
  simp only [divisorFlag,siftFlag,hh,Nat.lcm_dvd_iff]
  split_ifs <;> norm_num <;> tauto

theorem sifted_divisor_prefix {N p : ℕ} (hp : p.Coprime N) (hshort : p<N) (J : ℕ)
    (S : Finset ℕ) (hS : ∀ d∈S,0<d) (g : ℕ) (hg : 0<g) :
    |∑ j∈Icc 1 J,(divisorFlag g (j*N+p)*siftFlag S (j*N+p)-divisorFlag g (j*N-p)*siftFlag S (j*N-p))|≤(2:ℝ)^S.card := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => simpa [siftFlag] using reflected_divisor_prefix hg hp hshort J
  | @insert d S hd ih =>
    have hd' := hS d (mem_insert_self ..)
    have hs : ∀ b∈S,0<b := fun b hb => hS b (mem_insert_of_mem hb)
    have hl := Nat.lcm_pos hd' hg
    let F (b j : ℕ) := divisorFlag b (j*N+p)*siftFlag S (j*N+p)-divisorFlag b (j*N-p)*siftFlag S (j*N-p)
    have heq (j : ℕ) :
        divisorFlag g (j*N+p)*siftFlag (insert d S) (j*N+p)-divisorFlag g (j*N-p)*siftFlag (insert d S) (j*N-p)
          = F g j-F (Nat.lcm d g) j := by simp only [sift_insert,F]; ring
    simp only [heq,sum_sub_distrib,card_insert_of_notMem hd,pow_succ]
    exact (abs_sub ..).trans ((add_le_add (ih hs g hg) (ih hs _ hl)).trans_eq (by ring))

/-- Any sieve using a finite, even row-dependent collection of divisors has
prefix discrepancy at most two to the number of divisors. The bound is
independent of their sizes and of the number of shifts in the prefix. -/
theorem sifted_reflected_prefix {N p : ℕ} (hp : p.Coprime N) (hshort : p<N) (E : Finset ℕ)
    (hE : ∀ d∈E,0<d) (J : ℕ) :
    |∑ j∈Icc 1 J,(siftFlag E (j*N+p)-siftFlag E (j*N-p))|≤(2:ℝ)^E.card := by
  simpa [divisorFlag] using sifted_divisor_prefix hp hshort J E hE 1 (by decide)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sifted_split
#print axioms LiLiuRemoteSelberg.sifted_divisor_prefix
#print axioms LiLiuRemoteSelberg.sifted_reflected_prefix

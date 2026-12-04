import FrozenHyperbolaRank
import RemoteWeightedPairSplit

open Filter Finset

namespace LiLiuRemoteSelberg

theorem eventually_low_product_off {D η : ℝ} (hD : 1 ≤ D) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      ∀ (r : ℕ), (r:ℝ) ≤ 2*L^2 → ∀ s : Fin r → ℂ, (∀ i, 0 ≤ (s i).re) →
      ∀ z : EuclideanSpace ℂ (Fin r),
        |weightedPrimeOff N D s z (fun n m => if (n:ℝ)*m ≤ hyperbolaCutoff N then 1 else 0)| ≤
          η*L^2*‖z‖^2 := by
  classical
  filter_upwards [eventually_small_product_form hD hη] with N h
  intro inst he L r hr s hs z
  let X := Real.exp (D*L)
  let Q (n m : ℕ) := largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m ∧ (n:ℝ)*m ≤ hyperbolaCutoff N
  have hbound := h inst he r hr s hs z Q (fun n m hnm =>
    ⟨hnm.1.1.pos,hnm.2.1.1.pos,hnm.2.2⟩)
  have hform : weightedPrimeOff N D s z (fun n m => if (n:ℝ)*m ≤ hyperbolaCutoff N then 1 else 0) =
      maskedResidueForm N ⌊X⌋₊ X s z Q := by
    simp only [weightedPrimeOff,maskedResidueForm,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : largePrimeAt N n
    · simp only [hn,ite_true]
      apply sum_congr rfl
      intro m _
      by_cases hm : largePrimeAt N m <;> by_cases hnm : n = m <;>
        by_cases hcut : (n:ℝ)*m ≤ hyperbolaCutoff N <;> simp [Q,hn,hm,hnm,hcut,X,L]
    · simp [Q,hn]
  rw [hform]
  exact hbound

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_low_product_off

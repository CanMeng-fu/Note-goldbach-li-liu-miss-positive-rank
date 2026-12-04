import CentralCleanSamples
import RemotePrimeShellClasses

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach
open LiLiuRemoteSelberg LiLiuPositiveRank LiLiuCentralOddSamples
namespace LiLiuCentralCleanCells

/-- Compare the positive-residue contribution from every clean prime in a
cell with its actual opposite-residue contribution in the same full shell.
The inequality holds before averaging any mirror directions. -/
theorem eventually_clean_shell_contrast :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], GRH N →
      ∀ r : ℕ, 0<r → ∀ (i : Fin (2*r)) (x : Fin (2*r)→ℝ),
        let R := samplingShell N
        let c := fun p : ℕ => x i*oddSampleMap N r x p
        let w := Real.sqrt R/(8*(N.totient:ℝ))
        let Z := ∑ p ∈ cleanCell N r i,c p
        let plus := ∑ p ∈ cleanCell N r i,c p*shellMass N R (p:ZMod N)
        let minus := ∑ p ∈ cleanCell N r i,c p*shellMass N R (-(p:ZMod N))
        w*Z ≤ plus ∧ w*Z ≤ minus ∧ |plus-minus| ≤ (B/Real.log N)*(w*Z) := by
  obtain ⟨B,hB,h⟩ := eventually_shell_class_balance
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with N hN
  intro inst grh r hr i x R c w Z plus minus
  have pos (p : ℕ) (hp : p∈cleanCell N r i) : 0≤c p := mul_oddSample_nonneg hr hp x
  have unit (p : ℕ) (hp : p∈cleanCell N r i) : IsUnit (p:ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).mpr (mem_filter.mp (mem_filter.mp hp).1).2.2.1
  have floor (a : ZMod N) (ha : IsUnit a) : w ≤ shellMass N R a := (hN grh a ha).1
  refine ⟨?_,?_,?_⟩
  · change w*(∑ p∈_,c p) ≤ ∑ p∈_,_
    rw [mul_sum]
    exact sum_le_sum fun p hp => (mul_le_mul_of_nonneg_right (floor _ (unit p hp)) (pos p hp)).trans_eq (mul_comm _ _)
  · change w*(∑ p∈_,c p) ≤ ∑ p∈_,_
    rw [mul_sum]
    exact sum_le_sum fun p hp => (mul_le_mul_of_nonneg_right (floor _ (unit p hp).neg) (pos p hp)).trans_eq (mul_comm _ _)
  · dsimp only [plus,minus]
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    rw [←mul_assoc]
    change _ ≤ _*(∑ p∈_,c p)
    rw [mul_sum]
    apply sum_le_sum fun p hp => ?_
    rw [←mul_sub,abs_mul,abs_of_nonneg (pos p hp)]
    exact (mul_le_mul_of_nonneg_left (hN grh _ (unit p hp)).2 (pos p hp)).trans_eq (mul_comm _ _)

end LiLiuCentralCleanCells
#print axioms LiLiuCentralCleanCells.eventually_clean_shell_contrast

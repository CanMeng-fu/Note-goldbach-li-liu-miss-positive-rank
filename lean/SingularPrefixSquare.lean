import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.CentralFactorSquare

namespace LiLiuPositiveRank

open Conjectures.Goldbach.ShiftPairSieve.Foundation

/-- The platform's full prefix estimate, for the Euler product used by the pair sieve.
At platform revision 64c19718, the source declarations are CentralFactorSquare.lean:121
and BinaryShiftShortMixedEnergy.lean:3007. Their Euler products agree by reduction. -/
theorem singular_prefix_square_le_four (M : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, (CentralSelberg.singular j)^2) ≤ 4 * (M : ℝ) :=
  Conjectures.Goldbach.prefix_square M

theorem singular_prefix_square :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      (∑ j ∈ Finset.Icc 1 M, (CentralSelberg.singular j)^2) ≤ C * (M : ℝ) :=
  ⟨4, by norm_num, singular_prefix_square_le_four⟩

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.singular_prefix_square_le_four
#print axioms LiLiuPositiveRank.singular_prefix_square

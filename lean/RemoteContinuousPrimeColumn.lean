import RemoteGlobalPrimeColumns

open ConditionalGoldbach Finset LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

theorem continuous_large_prime_column (N : ℕ) [NeZero N] (D σ : ℝ) :
    Continuous (fun t : ℝ => oddSample (largePrimeLongSample N D (line σ t))) := by
  classical
  have hsample (χ : Character N) :
      Continuous (fun t : ℝ => largePrimeLongSample N D (line σ t) χ) := by
    unfold largePrimeLongSample
    apply Continuous.neg
    apply continuous_finsetSum
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.1.ne_zero
    simp only [longColumnCoeff, Complex.cpow_def_of_ne_zero hp0, line]
    fun_prop
  unfold oddSample
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun χ => continuous_const.mul (hsample χ.val)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.continuous_large_prime_column

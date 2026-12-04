import CentralOddDiagonal
import MirrorDiagonalCells
import ThetaCoprimeCell
import ThetaShortIntervals
import SingularSublog

namespace LiLiuCentralOddMass

open Filter MeasureTheory LiLiuPositiveRank LiLiuCentralOddDiagonal

private theorem cell_mass {N k r : ℕ} (hN : 16 ≤ N) (hr : 0 < r) (hrk : r ≤ k)
    (hθ : ∀ a b : ℝ, (N:ℝ)/4 ≤ a → b ≤ 3*(N:ℝ)/4 →
      (N:ℝ)/(200*(k:ℝ)) ≤ b-a → (b-a)/2 ≤ Chebyshev.theta b - Chebyshev.theta a)
    (i : Fin (2*r)) :
    (Real.log N / 8)*mirrorWidth r ≤ (∑ p ∈ mirrorPrimeCell N r i, Real.log (p:ℝ)^2)/N := by
  have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have kp : 0 < (k:ℝ) := by exact_mod_cast (lt_of_lt_of_le hr hrk)
  have rk : (r:ℝ) ≤ k := by exact_mod_cast hrk
  have w := mirrorWidth_pos hr
  have rwid : (16*(r:ℝ))*mirrorWidth r = 1 := by
    unfold mirrorWidth
    field_simp
  have idx : (i.val:ℝ) + 1 ≤ 2*r := by exact_mod_cast i.isLt
  let u := mirrorStart r i + mirrorWidth r/4
  let v := mirrorStart r i + 3*mirrorWidth r/4
  have hu : 1/3 ≤ u := by
    dsimp [u,mirrorStart]
    linarith [mul_nonneg (Nat.cast_nonneg i.val : 0 ≤ (i.val:ℝ)) w.le]
  have hv : v < 1/2 := by
    dsimp [v,mirrorStart]
    nlinarith only [rwid, w, mul_le_mul_of_nonneg_right idx w.le]
  have vd : v-u = mirrorWidth r/2 := by dsimp [v,u]; ring
  have uv : u ≤ v := by linarith
  have hlen : (N:ℝ)/(200*(k:ℝ)) ≤ N*v-N*u := by
    rw [← mul_sub, vd]
    have step : 1/(200*(k:ℝ)) ≤ mirrorWidth r / 2 := by
      rw [mirrorWidth, div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    convert mul_le_mul_of_nonneg_left step npos.le using 1; ring
  have theta := hθ ((N:ℝ)*u) (N*v)
    (by nlinarith only [mul_nonneg npos.le (sub_nonneg.mpr hu),npos]) (by
      nlinarith only [mul_nonneg npos.le (sub_nonneg.mpr hv.le),npos]) hlen
  have sq := LiLiuThetaCells.central_prime_squares hN hu uv hv
  have hlog := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega))
  apply (le_div_iff₀ npos).mpr
  calc
    _ = (Real.log N / 2) * ((N*v-N*u)/2) := by rw [← mul_sub, vd]; ring
    _ ≤ (Real.log N / 2) * (Chebyshev.theta (N*v) - Chebyshev.theta (N*u)) :=
      mul_le_mul_of_nonneg_left theta (by positivity)
    _ ≤ _ := sq

/-- Each entire prime cell carries logarithmic weight uniformly over the frozen scales. -/
theorem eventually_prime_cell_mass :
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log N)^2⌋₊
      ∀ r : ℕ, 0 < r → r ≤ k → ∀ i : Fin (2*r),
        (Real.log N / 8)*mirrorWidth r ≤ (∑ p ∈ mirrorPrimeCell N r i, Real.log (p:ℝ)^2)/N := by
  filter_upwards [LiLiuThetaShortIntervals.central_short_theta_mass,
    eventually_ge_atTop (16 : ℕ)] with N h hN
  intro k r hr hrk i
  exact cell_mass hN hr hrk h i

/-- The coprime sample diagonal in every frozen mirror direction has a
uniform logarithmic lower bound at all scales up to k. -/
theorem eventually_diagonal_log_lower :
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log N)^2⌋₊
      ∀ r : ℕ, 0 < r → r ≤ k → ∀ x : Fin (2*r) → ℝ,
        mirrorDiagonalConstant * (Real.log N/8) * (∑ i, x i^2) ≤
          sampleDiagonal N (mirrorTest r x) := by
  filter_upwards [eventually_prime_cell_mass] with N h
  intro k r hr hrk x
  exact mirror_coprime_diagonal_lower hr _ (h r hr hrk) x

/-- Under the frozen central-mass condition, all 2k real mirror directions
retain order log N in the odd residue Gram before subtracting its diagonal. -/
theorem eventually_oddGram_log_lower :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2) * singularSeries N / (32*k) →
      ∀ r : ℕ, 0 < r → r ≤ k → ∀ x : Fin (2*r) → ℝ, (∑ i, x i^2) = 1 →
        (mirrorDiagonalConstant / 16) * Real.log N ≤ oddGram N (mirrorTest r x) := by
  filter_upwards [eventually_diagonal_log_lower, eventually_mirror_oddGram_lower,
    singularSeries_sublog (mirrorDiagonalConstant/8) (div_pos mirrorDiagonalConstant_pos (by norm_num))]
    with N diagonal odd hσ
  intro instN k hm r hr hk x hx
  have d := diagonal r hr hk x
  rw [hx,mul_one] at d
  have p := odd hm r hr hk x hx
  linarith only [d,p,hσ]

end LiLiuCentralOddMass

#print axioms LiLiuCentralOddMass.eventually_diagonal_log_lower
#print axioms LiLiuCentralOddMass.eventually_oddGram_log_lower

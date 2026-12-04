import DilationRank
import FrozenReduction
import RealSpectralTests
import ResidueSquares
import TestReality

namespace LiLiuDilationBridge

open ConditionalGoldbach GoldbachSpectral435 LiLiuPositiveRank MeasureTheory
open GoldbachSpectral435.FiniteDiscrepancy LiLiuResidueSquares Finset

/-- The excess of the odd residue energy over the three terms it must cover. -/
noncomputable def residueExcess (N d : ℕ) [NeZero N] (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ a : ZMod N, (residueSample N (d*N) f a - residueSample N (d*N) f (-a))^2 -
    (t * normFunctional (d*N) f (alpha N) + (continuousModel N d f).re +
      ∑ n ∈ (range (d*N)).filter (fun n => n.Coprime N), (sampleValue (d*N) n f)^2)

/-- A lower bound for the odd residue sums in each unit direction of a family
of k real weights suffices for k complex positive eigenvalue indices. -/
theorem rank_of_dilated_residue_squares {N k d : ℕ} [NeZero N] (hd : 0 < d)
    (he : Even N) (hl : Real.exp 10 < (N : ℝ)) (hg : frozenLocalGRH N)
    (F : (Fin k → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (W : ∀ x, FiniteModelWeight (F x))
    {t : ℝ} (ht : 0 < t)
    (hdisc : ∀ x, (∑ i, x i^2) = 1 → 0 < residueExcess N d t (F x)) :
    let H := Lp ℂ 2 (LiLiuPositiveRank.hardyMeasure N)
    ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
      frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
      Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j : ℂ) • basis j) ∧
      ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  obtain ⟨_, _, ha⟩ := large_parameters hl
  let T := residualOperator ha N
  let M := d*N
  have hm : 0 < M := Nat.mul_pos hd (NeZero.pos N)
  let J := testFamily hm (PhysicalTests.sample_line hl) F W
  obtain ⟨_,_,hc,hsa,_,⟨sp⟩,_⟩ := proposition_5_3 N he hl hg ha
  refine ⟨sp.basis, sp.values, T, ?_, hc, hsa, sp.squareSummable, sp.diagonal, ?_⟩
  · exact LiLiuHardyBridge.realizes_of_upstream_pairing N (by omega) hg T
      (proposition_5_4_kernel_pairing N he hl hg ha)
  · apply rank_from_real_pairings sp.basis sp.values T sp.diagonal sp.squareSummable J ht
    · intro x y
      exact RCLike.conj_eq_iff_im.mp (PhysicalTests.inner_real N M hl hm (F x) (F y) (W x) (W y))
    · intro x y
      exact RCLike.conj_eq_iff_im.mp (PhysicalTests.residual_real N M hm he hl hg ha
        (F x) (F y) (W x) (W y))
    · intro x hx
      obtain ⟨hn,hq⟩ := exact_form N d hd he hl hg ha (F x) (W x)
      change ‖J x‖^2 = _ at hn
      change inner ℂ (J x) (T (J x)) = _ at hq
      rw [hn, hq, Complex.sub_re, arithmetic_re_eq_residue_squares]
      have hp := hdisc x hx
      unfold residueExcess at hp
      linarith only [hp]

/-- The residue inequality on a real k-plane at some integer scale for every
sufficiently large eligible modulus. -/
def UniformResidueExcess : Prop :=
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      Real.exp 10 < (N : ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2) * LiLiuPositiveRank.singularSeries N /
        (32 * (k : ℝ)) →
      ∃ (d : ℕ) (_ : 0 < d) (F : (Fin k → ℝ) →ₗ[ℝ] (ℝ → ℝ))
        (_ : ∀ x, FiniteModelWeight (F x)),
        ∀ x, (∑ i, x i^2) = 1 → 0 < residueExcess N d (LiLiuFrozenReduction.cutoff N) (F x)

/-- Uniform residue estimates under the precise small-central-mass hypothesis
imply the entire frozen proposition, at its stated cutoff and multiplicity. -/
theorem frozen_of_uniform_residue_excess (bounds : UniformResidueExcess) :
    LiLiuFrozenReduction.Goal := by
  obtain ⟨N₀,h⟩ := bounds
  refine ⟨frozen_product_and_floor.1, mirror_mass_pos, N₀, ?_⟩
  intro N instN hn he hl hg hm
  obtain ⟨d,hd,F,W,positive⟩ := h N hn he hl hg hm
  obtain ⟨b,μ,T,hT,hc,hsa,hs,hdiag,ix⟩ :=
    rank_of_dilated_residue_squares hd he hl hg F W (LiLiuFrozenReduction.cutoff_pos N) positive
  exact ⟨b,μ,⟨T,hT,hc,hsa,hs,hdiag⟩,ix⟩

end LiLiuDilationBridge

#print axioms LiLiuDilationBridge.rank_of_dilated_residue_squares
#print axioms LiLiuDilationBridge.frozen_of_uniform_residue_excess

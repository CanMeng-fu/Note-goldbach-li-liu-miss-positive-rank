import RemoteMixingMargin
import MirrorSpectrum

namespace LiLiuRemoteDetection

open ConditionalGoldbach GoldbachSpectral435 LiLiuPositiveRank
open GoldbachSpectral435.PhysicalTests

/-- The Riesz representative of the finite central test is the explicit
mirror vector in the frozen Hardy measure. -/
theorem centralMap_eq_hardyVectorMap {N r : ℕ} [NeZero N]
    (hl : Real.exp 10 < (N : ℝ)) (hr : 0 < r) (x : Fin (2*r) → ℝ) :
    centralMap hl hr x = hardyVectorMap N r (NeZero.pos N) hr x := by
  let f := mirrorTest r x
  let w := mirrorWeight hr x
  apply ext_inner_right ℂ
  intro v
  change paperInner v (testVector N N (NeZero.pos N) f w) =
    paperInner v (hardyVectorMap N r (NeZero.pos N) hr x)
  rw [← testVector_rep N N (NeZero.pos N) f w _ (by norm_num) (sample_line hl),
    finiteFunctionalValue_density N (NeZero.pos N) _ ((FiniteModel.companion_contDiff w).of_le
      (by norm_num)) _ _ (FiniteModel.companion_support_subset w) _ (by norm_num) (sample_line hl)]
  exact (LiLiuMirrorRieszBridge.paperInner_mirror_eq_density N r (NeZero.pos N) hr x v).symm

theorem centralMap_norm_sq {N r : ℕ} [NeZero N] (hl : Real.exp 10 < (N : ℝ))
    (hr : 0 < r) (x : Fin (2*r) → ℝ) :
    ‖centralMap hl hr x‖ ^ 2 = physicalEnergy N (mirrorTest r x) := by
  rw [centralMap_eq_hardyVectorMap hl hr x]
  exact hardyVectorMap_norm_physical (NeZero.pos N) hr x

theorem centralMap_quadratic {N r : ℕ} [NeZero N] (he : Even N)
    (hl : Real.exp 10 < (N : ℝ)) (hg : frozenLocalGRH N) (ha : alpha N < beta)
    (hr : 0 < r) (x : Fin (2*r) → ℝ) :
    (inner ℂ (centralMap hl hr x) (residualOperator ha N (centralMap hl hr x))).re =
      mirrorPhysicalForm N r (LiLiuPositiveRank.singularSeries N) x := by
  rw [centralMap_eq_hardyVectorMap hl hr x]
  exact LiLiuMirrorSpectrum.actual_physical_quadratic N r he hl hg ha (NeZero.pos N) r hr le_rfl x

end LiLiuRemoteDetection

#print axioms LiLiuRemoteDetection.centralMap_eq_hardyVectorMap
#print axioms LiLiuRemoteDetection.centralMap_norm_sq
#print axioms LiLiuRemoteDetection.centralMap_quadratic

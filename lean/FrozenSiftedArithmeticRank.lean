import RemoteLowSiftedForm
import FrozenFarArithmeticRank

noncomputable section
open Filter MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology

namespace LiLiuRemoteSelberg

theorem lowPowerMax_controlled {a : ℝ} (ha : 0<a) (ha2 : a<2) :
    LowCutControlled (fun N => lowPowerMax N a) := by
  intro η θ hη hθ
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_low_sifted_form ha ha2 hη hθ,hlog.eventually_ge_atTop 1] with N h hf
  change (1:ℝ) ≤ Real.log (N:ℝ) at hf
  have hH : 1 ≤ lowPowerMax N a := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hf ha.le)
  intro he r X hX s hs
  exact h he (lowPowerMax N a) hH le_rfl hX s hs

/-- Each admissible coefficient space only needs a lower bound from pairs
with at least one prime power exceeding N times the indicated logarithmic power. -/
theorem sifted_far_arithmetic_floor_suffices {a c : ℝ} (ha : 0<a) (ha2 : a<2) (hc : 1<c) :
    ∃ D : ℝ, 1 ≤ D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        FarArithmeticFloorAt (fun n => lowPowerMax n a) N k D c) → Goal) :=
  far_arithmetic_floor_suffices_at _ (lowPowerMax_controlled ha ha2) hc

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.lowPowerMax_controlled
#print axioms LiLiuRemoteSelberg.sifted_far_arithmetic_floor_suffices

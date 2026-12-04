import RemoteLowOffDiagonal
import RemoteLowSiftedMass

noncomputable section
open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

/-- At any fixed exponent below two, the low off-diagonal form costs an
arbitrarily small proportion of the coefficient dimension. -/
theorem eventually_low_sifted_form {a η θ : ℝ} (ha : 0 < a) (ha2 : a < 2) (hη : 0 < η) (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℕ, 1 ≤ H → H ≤ lowPowerMax N a →
      ∀ {r : ℕ} {X : ℝ}, 1 < X → ∀ s : Fin r → ℂ, (∀ j, 0 ≤ (s j).re) →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, |lowOffDiagonal N H X s z| ≤ η*(Real.log N)^2*‖z‖^2 := by
  filter_upwards [eventually_low_sifted_mass ha ha2 (show 0 < θ*η/4 by positivity),
    eventually_ge_atTop (2:ℕ)] with N hmass hN
  intro he H hH hH' r X hX s hs
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hscale : 0 < η*(Real.log N)^2 := by positivity
  obtain ⟨W,hcod,hform⟩ := low_offDiagonal_of_mass hX hscale s hs (hmass he H hH hH')
  refine ⟨W,?_,hform⟩
  apply (mul_le_mul_iff_left₀ hscale).mp
  exact hcod.trans_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_low_sifted_form

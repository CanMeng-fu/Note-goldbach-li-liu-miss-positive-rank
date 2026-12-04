import RemoteGammaPole
import RemoteZetaPole
import RemoteDiagonalPole

noncomputable section
open Complex Filter Set ConditionalGoldbach LiLiuRemoteBaseline
open scoped Topology ComplexConjugate

namespace LiLiuRemotePole

/-- Exact single-pole coefficient of the *sum* of the two frozen deterministic
terms, along the diagonal at a fixed modulus and a fixed real frequency. -/
theorem diagonal_model_first_pole (N : ℕ) [NeZero N] (he : Even N) (γ : ℝ) :
    Tendsto (fun w : ℝ => (w:ℂ) * (diagonalSeries N w +
      continuedModel N ((w:ℂ)/2+line 0 γ) ((w:ℂ)/2+conj (line 0 γ))))
      (𝓝[>] 0) (𝓝 (((logDeriv Gamma ((3/2+line 0 γ)/2)).re : ℂ)
        - Complex.log ((Real.pi:ℂ)/N) - conductorCorrection N)) := by
  have h := ((LiLiuRemoteDiagonal.tendsto_mul_diagonal_difference N).add
    LiLiuRemoteZeta.mul_deriv_logDeriv_sub_pole_tendsto).add
      (continuedModel_first_pole N he (NeZero.pos N) γ)
  have eq : poleCoefficient N γ = ((logDeriv Gamma ((3/2+line 0 γ)/2)).re : ℂ)
      - Complex.log ((Real.pi:ℂ)/N) - conductorCorrection N := by
    rw [poleCoefficient,gammaPair_deriv_zero_real]; ring
  rw [zero_add,zero_add,eq] at h
  exact h.congr (fun w => by ring)

end LiLiuRemotePole

#print axioms LiLiuRemotePole.diagonal_model_first_pole

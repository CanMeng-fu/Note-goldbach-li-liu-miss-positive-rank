import RemoteActualShortGram
import RemoteShortDeficit

open Filter Complex ConditionalGoldbach LiLiuRemotePole LiLiuRemoteShortGram LiLiuRemoteMoment
open scoped Topology ComplexConjugate
namespace LiLiuRemoteMoment

/-- The exact frozen deterministic baseline minus the normalized Gram of the
short odd-character polynomials has the strictly positive Laplace tail as limit. -/
theorem actual_character_deficit_limit (γ : ℝ) (a c : ℂ) (hu : 1 < (a+conj c).re) :
    Tendsto (fun N => (diagonalSeries N (stripWidth N (a+conj c)) +
      continuedModel N (line 0 γ+stripWidth N a) (conj (line 0 γ)+stripWidth N (conj c)))/
      (Real.log N:ℂ)^2 -
        (if h : N = 0 then 0 else
          let _ : NeZero N := ⟨h⟩
          actualShortGram N γ a c))
      evenAtTop (𝓝 (Complex.exp (-(a+conj c))/(a+conj c))) := by
  apply (short_deficit_limit γ a (conj c) hu).congr'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop (4:ℕ)] with N hn he
  have hnz : N ≠ 0 := by omega
  let _ : NeZero N := ⟨hnz⟩
  simp only [dite_eq_right hnz]
  rw [actual_short_gram_eq N he hn γ a c]
  rfl

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.actual_character_deficit_limit

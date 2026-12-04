import RemoteSelbergTruncation
import ConditionalGoldbach.Proofs.CharacterAverageAssembly

noncomputable section
open ConditionalGoldbach Complex

namespace LiLiuRemoteSelberg
attribute [local instance] ConditionalGoldbach.conductorNeZero

/-- The error at positive width σ is controlled by the logarithmic derivative
on the wider line r, with explicit cost r/σ. -/
theorem odd_character_narrow_truncation :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N], 4 ≤ N → GRH N →
      ∀ χ ∈ oddCharacters N, ∀ {X σ r : ℝ}, 2 ≤ X → 0 < σ → σ ≤ r → r ≤ 1 → ∀ t : ℝ,
        ‖-logDerivative χ (line σ t) - smoothedDirichletPolynomial χ X (1/2+line σ t)‖ ≤
          perronZeroCoefficient X σ*(r/σ)*
            (‖logDerivative χ (line r t)‖ + C*Real.log ((N:ℝ)*(|t|+2))) + 16 + 10*eulerSize N := by
  obtain ⟨C,hC,hcompare⟩ := zeroPoisson_logDerivative_comparison
  refine ⟨C,hC,?_⟩
  intro N inst hN hg χ hχ X σ r hX hσ hσr hr t
  have hr0 := hσ.trans_le hσr
  have hnon := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
  have hw := zeroPoisson_width_comparison χ hnon hσ hσr t
  have h := (abs_le.mp (hcompare N inst hN hg χ hχ r t hr0 hr)).2
  have hp : zeroPoisson χ r t ≤ ‖logDerivative χ (line r t)‖ + C*Real.log ((N:ℝ)*(|t|+2)) := by
    linarith only [h, Complex.re_le_norm (logDerivative χ (line r t))]
  have ha := hw.trans (mul_le_mul_of_nonneg_left hp (div_nonneg hr0.le hσ.le))
  have hb := mul_le_mul_of_nonneg_left ha (perronZeroCoefficient_nonneg (by linarith : 1<X) hσ)
  apply (odd_character_poisson_truncation hg χ hχ hX hσ t).trans
  rw [mul_assoc (perronZeroCoefficient X σ)]
  linarith only [hb]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.odd_character_narrow_truncation

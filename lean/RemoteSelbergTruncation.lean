import ConditionalGoldbach.Proofs.SpectralPerronTruncation
import ConditionalGoldbach.Proofs.SpectralPerronGamma
import ConditionalGoldbach.Proofs.CharacterPoissonComparison
import RemoteSelbergEuler

noncomputable section
open ConditionalGoldbach Complex MeasureTheory
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg
attribute [local instance] ConditionalGoldbach.conductorNeZero

set_option maxHeartbeats 1200000 in
/-- The frozen Perron contour computation with the sharper bound for the
Euler factors at primes dividing N. The integrals follow
ConditionalGoldbach.Proofs.SpectralPerronTruncation at c55db645. -/
private theorem refined_truncation {N : ℕ} [NeZero N]
    (hGRH : GRH N) (χ : Character N) (hχ : χ ∈ oddCharacters N)
    {X σ : ℝ} (hX : 1 < X) (hσ : 0 < σ) (t C : ℝ)
    (hGi : Integrable (fun τ : ℝ => smoothedPerronKernel X (line 1 (2*Real.pi*τ)) *
      ((logDeriv Gamma ((1/2+line σ t+line 1 (2*Real.pi*τ)+1)/2) -
        logDeriv Gamma ((1/2+line σ t+1)/2))/2)))
    (hGb : ‖∫ τ : ℝ, smoothedPerronKernel X (line 1 (2*Real.pi*τ)) *
      ((logDeriv Gamma ((1/2+line σ t+line 1 (2*Real.pi*τ)+1)/2) -
        logDeriv Gamma ((1/2+line σ t+1)/2))/2)‖ ≤ C) :
    ‖-logDerivative χ (line σ t) - smoothedDirichletPolynomial χ X (1/2+line σ t)‖ ≤
      perronZeroCoefficient X σ * zeroPoisson χ σ t + C + 10*eulerSize N := by
  let s := line σ t
  let v : ℝ → ℂ := fun τ => line 1 (2*Real.pi*τ)
  let K : ℝ → ℂ := fun τ => smoothedPerronKernel X (v τ)
  let Z : ℝ → ℂ := fun τ => zeroDifference χ.primitiveCharacter (1/2+s+v τ) (1/2+s)
  let G : ℝ → ℂ := fun τ =>
    (logDeriv Gamma ((1/2+s+v τ+1)/2)-logDeriv Gamma ((1/2+s+1)/2))/2
  let E : ℝ → ℂ := fun τ => eulerCorrection χ (1/2+s+v τ)
  have hu : 1/2 ≤ (1/2+s).re := by simp [s,line]; exact hσ.le
  have hχn := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
  have hKi : Integrable K := (smoothedPerronKernel_integral hX (by norm_num : (0:ℝ)<1)).1
  have hKv : (∫ τ : ℝ, K τ) = 1 := (smoothedPerronKernel_integral hX (by norm_num : (0:ℝ)<1)).2
  have hZi : Integrable (fun τ => K τ * Z τ) :=
    (perron_zeroDifference_integral hGRH χ hχn hX (by norm_num) hσ t).1
  have hZv : (∫ τ : ℝ, K τ * Z τ) = ∑' p : ZeroIndex χ.primitiveCharacter,
      smoothedPerronKernel X (p.val.1-(1/2+s)) :=
    (perron_zeroDifference_integral hGRH χ hχn hX (by norm_num) hσ t).2
  have hEi : Integrable (fun τ => E τ * K τ) :=
    (eulerCorrection_perron_integral χ hu hX (by norm_num : (0:ℝ)<1)).1
  have hEi0 := hKi.const_mul (eulerCorrection χ (1/2+s))
  have hgi0 := hKi.const_mul (-logDerivative χ s)
  have he (τ : ℝ) : -logDerivative χ (s+v τ) * K τ =
      (-logDerivative χ s)*K τ - K τ*Z τ + K τ*G τ - E τ*K τ +
        eulerCorrection χ (1/2+s)*K τ := by
    have hh := logDerivative_difference_zero_expansion hGRH χ hχ s (v τ)
      (by simpa [s,line] using hσ) (by simp [s,v,line]; linarith)
    dsimp [Z,G,E]
    linear_combination -K τ*hh
  have hp := smoothedPolynomial_perron_initial χ hX (by norm_num : (0:ℝ)<1)
    (1/2+s) (by simp [s,line]; linarith)
  have hp' : (∫ τ : ℝ, -logDerivative χ (s+v τ)*K τ) =
      smoothedDirichletPolynomial χ X (1/2+s) := by
    simpa only [show (1/2+s:ℂ)-1/2 = s by ring, v, K] using hp
  have hGi' : Integrable (fun τ => K τ * G τ) := hGi
  have h₁ : Integrable (fun τ => (-logDerivative χ s)*K τ-K τ*Z τ) := hgi0.sub hZi
  have h₂ : Integrable (fun τ => (-logDerivative χ s)*K τ-K τ*Z τ+K τ*G τ) := h₁.add hGi'
  have h₃ : Integrable (fun τ => (-logDerivative χ s)*K τ-K τ*Z τ+K τ*G τ-E τ*K τ) := h₂.sub hEi
  simp_rw [he] at hp'
  rw [integral_add h₃ hEi0, integral_sub h₂ hEi,
    integral_add h₁ hGi', integral_sub hgi0 hZi,
    integral_const_mul, integral_const_mul, hKv, mul_one, mul_one, hZv] at hp'
  have herror : -logDerivative χ s-smoothedDirichletPolynomial χ X (1/2+s) =
      ((∑' p : ZeroIndex χ.primitiveCharacter, smoothedPerronKernel X (p.val.1-(1/2+s))) -
        ∫ τ : ℝ, K τ*G τ) +
      ((∫ τ : ℝ, E τ*K τ)-eulerCorrection χ (1/2+s)) := by
    linear_combination hp'
  change ‖-logDerivative χ s-smoothedDirichletPolynomial χ X (1/2+s)‖ ≤ _
  rw [herror]
  apply (norm_add_le _ _).trans
  have hZb := (smoothedPerron_nontrivial_zero_sum_bound hGRH χ hχn hX hσ (t := t)).2
  have hEb := eulerCorrection_perron_error_sharp χ hu hX (by norm_num : (0:ℝ)<1)
  rw [norm_sub_rev] at hEb
  have hG : ‖∫ τ : ℝ, K τ*G τ‖ ≤ C := hGb
  have hz := norm_sub_le
    (∑' p : ZeroIndex χ.primitiveCharacter, smoothedPerronKernel X (p.val.1-(1/2+s)))
    (∫ τ : ℝ, K τ*G τ)
  exact add_le_add (hz.trans (add_le_add hZb hG)) hEb

/-- The truncation error in terms of the zero Poisson sum at the original
width, before comparing it with a logarithmic derivative. -/
theorem odd_character_poisson_truncation {N : ℕ} [NeZero N] (hGRH : GRH N)
    (χ : Character N) (hχ : χ ∈ oddCharacters N) {X σ : ℝ}
    (hX : 2 ≤ X) (hσ : 0 < σ) (t : ℝ) :
    ‖-logDerivative χ (line σ t) - smoothedDirichletPolynomial χ X (1/2+line σ t)‖ ≤
      perronZeroCoefficient X σ * zeroPoisson χ σ t + 16 + 10*eulerSize N := by
  have hu : 1/2 ≤ (1/2+line σ t).re := by simp [line]; exact hσ.le
  obtain ⟨hi,hb⟩ := gamma_perron_integral_bound hX (by norm_num : (0:ℝ)<1) hu
  exact refined_truncation hGRH χ hχ (by linarith) hσ t 16 hi hb

/-- Uniform truncation for the actual odd characters, with a sublogarithmic
imprimitive Euler error and an absolute gamma error. -/
theorem odd_character_truncation :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N], 4 ≤ N → GRH N →
      ∀ χ ∈ oddCharacters N, ∀ {X σ : ℝ}, 2 ≤ X → 0 < σ → σ ≤ 1 → ∀ t : ℝ,
        ‖-logDerivative χ (line σ t) - smoothedDirichletPolynomial χ X (1/2+line σ t)‖ ≤
          perronZeroCoefficient X σ * (‖logDerivative χ (line σ t)‖ +
            C*Real.log ((N:ℝ)*(|t|+2))) + 16 + 10*eulerSize N := by
  obtain ⟨C,hC,hcomp⟩ := zeroPoisson_logDerivative_comparison
  refine ⟨C,hC,?_⟩
  intro N inst hN hg χ hχ X σ hX hσ hσ1 t
  have hx : 1 < X := by linarith
  apply (odd_character_poisson_truncation hg χ hχ hX hσ t).trans
  have h := (abs_le.mp (hcomp N inst hN hg χ hχ σ t hσ hσ1)).2
  have hp : zeroPoisson χ σ t ≤ ‖logDerivative χ (line σ t)‖ + C*Real.log ((N:ℝ)*(|t|+2)) := by
    linarith only [h, Complex.re_le_norm (logDerivative χ (line σ t))]
  linarith only [mul_le_mul_of_nonneg_left hp (perronZeroCoefficient_nonneg hx hσ)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.odd_character_poisson_truncation
#print axioms LiLiuRemoteSelberg.odd_character_truncation

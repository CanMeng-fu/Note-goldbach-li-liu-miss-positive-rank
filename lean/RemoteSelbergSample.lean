import RemoteSelbergTruncation
import RemoteSelbergAbsorption
import ConditionalGoldbach.Proofs.CharacterReferencePolynomial

noncomputable section
open ConditionalGoldbach LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

def shortSample (N : ℕ) (s : ℂ) (χ : Character N) : ℂ :=
  -smoothedDirichletPolynomial χ ((N:ℝ)/2) (1/2+s)

theorem shortSample_norm_le {N : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (t : ℝ) :
    ‖oddSample (shortSample N (line σ t))‖ ≤ 4/σ := by
  have hb := smoothed_polynomial_average_bound N he hN σ t hσ
  have heq : ‖oddSample (shortSample N (line σ t))‖^2 ≤
      (1+σ)*(Real.log 4+4)/σ^2 := by
    rw [oddSample_norm_sq]
    simpa only [shortSample,norm_neg] using hb
  apply le_of_sq_le_sq _ (by positivity)
  apply heq.trans
  rw [div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hσ)]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))
  nlinarith [mul_nonneg (show 0 ≤ 1-σ by linarith) (show 0 ≤ Real.log 4 by positivity)]

/-- The true odd-character sample is close in its normalized Euclidean norm
to the polynomial of length N/2. The coefficient of the logarithmic height
is the decaying Selberg factor, including for imprimitive characters. -/
theorem shortSample_error :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N], Even N → 4 ≤ N → GRH N →
      ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 → ∀ t : ℝ,
      let a := perronZeroCoefficient ((N:ℝ)/2) σ
      a < 1 →
      ‖oddSample (fun χ : Character N => logDerivative χ (line σ t)) -
          oddSample (shortSample N (line σ t))‖ ≤
        (a*(4/σ+C*Real.log ((N:ℝ)*(|t|+2))) + (16+10*eulerSize N))/(1-a) := by
  obtain ⟨C,hC,htrunc⟩ := odd_character_truncation
  refine ⟨C,hC,?_⟩
  intro N inst he hn hg σ hs hs1 t a ha
  have hnR : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hX : 2 ≤ (N:ℝ)/2 := by linarith
  have ha0 : 0 ≤ a := perronZeroCoefficient_nonneg (by linarith : 1 < (N:ℝ)/2) hs
  have hh : 0 ≤ Real.log ((N:ℝ)*(|t|+2)) := by
    apply Real.log_nonneg
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (abs_nonneg t)]
  have hE : 0 ≤ eulerSize N := Finset.sum_nonneg (fun i _ => div_nonneg
    (Real.log_natCast_nonneg i) (Real.sqrt_nonneg _))
  have herr (χ : Character N) (hχ : χ ∈ oddCharacters N) :
      ‖logDerivative χ (line σ t) - shortSample N (line σ t) χ‖ ≤
        a*(‖logDerivative χ (line σ t)‖+C*Real.log ((N:ℝ)*(|t|+2))) + (16+10*eulerSize N) := by
    have h := htrunc hn hg χ hχ hX hs hs1 t
    rw [show ∀ g p : ℂ, -g-p = -(g+p) from fun _ _ => by ring, norm_neg] at h
    simpa only [shortSample, sub_neg_eq_add, add_assoc] using h
  apply (oddSample_relative_absorption he hn _ _ ha0 ha (mul_nonneg hC.le hh)
    (by positivity) herr).2.trans
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ha.le)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ ha0
  exact add_le_add_left (shortSample_norm_le he hn hs hs1 t) _

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shortSample_norm_le
#print axioms LiLiuRemoteSelberg.shortSample_error

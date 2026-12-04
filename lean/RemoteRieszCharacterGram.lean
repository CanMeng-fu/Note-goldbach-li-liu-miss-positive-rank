import RemoteRieszGram
import ConditionalGoldbach.Proofs.Characters

noncomputable section
open ConditionalGoldbach Finset

namespace LiLiuRemoteReflection

/-- Euclidean coordinates for the normalized average over odd characters. -/
def oddSample {N : ℕ} [NeZero N] (g : Character N → ℂ) :
    EuclideanSpace ℂ {χ : Character N // χ ∈ oddCharacters N} :=
  WithLp.toLp 2 (fun χ => (Real.sqrt (2/(N.totient : ℝ)) : ℂ) * g χ.val)

theorem oddSample_norm_sq {N : ℕ} [NeZero N] (g : Character N → ℂ) :
    ‖oddSample g‖^2 = (2/(N.totient : ℝ)) * ∑ χ ∈ oddCharacters N, ‖g χ‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ χ : {χ : Character N // χ ∈ oddCharacters N},
    ‖(Real.sqrt (2/(N.totient : ℝ)) : ℂ) * g χ.val‖^2) = _
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (show 0 ≤ 2/(N.totient : ℝ) by positivity), ← mul_sum]
  rw [Finset.sum_coe_sort (oddCharacters N) (fun χ => ‖g χ‖^2)]

private lemma odd_mass {N : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N) :
    (2/(N.totient : ℝ)) * ((oddCharacters N).card : ℝ) = 1 := by
  have hneg : (1 : ZMod N) ≠ -1 := by
    intro h
    have := ZMod.neg_one_eq_one_iff.mp h.symm
    omega
  have hp := lemma_3_1_odd_orthogonality N he hN 1 1
  simp [hneg] at hp
  apply Complex.ofReal_injective
  push_cast
  exact hp

theorem oddSample_norm_le {N : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (g : Character N → ℂ) {B : ℝ} (hg : ∀ χ ∈ oddCharacters N, ‖g χ‖ ≤ B) :
    ‖oddSample g‖ ≤ B := by
  have hm := odd_mass he hN
  have hex : (oddCharacters N).Nonempty := by
    by_contra! h
    simp [h] at hm
  obtain ⟨χ,hχ⟩ := hex
  have hB := (norm_nonneg _).trans (hg χ hχ)
  apply le_of_sq_le_sq _ hB
  rw [oddSample_norm_sq]
  calc
    _ ≤ (2/(N.totient : ℝ)) * ∑ _χ ∈ oddCharacters N, B^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun ψ hψ => pow_le_pow_left₀ (norm_nonneg _) (hg ψ hψ) 2
    _ = B^2 := by simp only [sum_const, nsmul_eq_mul, ← mul_assoc, hm, one_mul]

/-- Coordinatewise errors preserve the normalized odd-character Gram estimate with factor r. -/
theorem odd_character_gram_perturbation {N r : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (g p : Fin r → Character N → ℂ) {B ε : ℝ}
    (hg : ∀ i χ, χ ∈ oddCharacters N → ‖g i χ‖ ≤ B)
    (hp : ∀ i χ, χ ∈ oddCharacters N → ‖g i χ-p i χ‖ ≤ ε)
    (z : EuclideanSpace ℂ (Fin r)) :
    |‖∑ i, z i • oddSample (g i)‖^2 - ‖∑ i, z i • oddSample (p i)‖^2| ≤
      (r : ℝ)*ε*(2*B+ε)*‖z‖^2 := by
  apply gram_perturbation_le _ _ (fun i => oddSample_norm_le he hN _ (hg i)) _ z
  intro i
  have hdiff : oddSample (g i) - oddSample (p i) = oddSample (fun χ => g i χ-p i χ) := by
    ext χ
    change _ * g i χ.val - _ * p i χ.val = _ * (g i χ.val-p i χ.val)
    ring
  rw [hdiff]
  exact oddSample_norm_le he hN _ (hp i)

end LiLiuRemoteReflection

#print axioms LiLiuRemoteReflection.oddSample_norm_sq
#print axioms LiLiuRemoteReflection.odd_character_gram_perturbation

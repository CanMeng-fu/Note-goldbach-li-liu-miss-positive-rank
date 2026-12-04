import RemoteCriticalFactorEnergy

noncomputable section
open Finset ConditionalGoldbach Complex

namespace LiLiuRemoteSelberg

theorem odd_character_energy_bound {N : ℕ} [NeZero N] (S : Finset (Character N)) (p : ℕ)
    (a b : Character N→ℂ) {A L : ℝ} (hA : (∑ χ∈S,‖a χ‖^2)≤(N.totient:ℝ)*A)
    (hB : (∑ χ∈S,‖b χ‖^2)≤(N.totient:ℝ)*L) :
    ‖(2/(N.totient:ℂ))*(∑ χ∈S,χ p*a χ*b χ)‖≤2*Real.sqrt A*Real.sqrt L := by
  have hn : (0:ℝ)<N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hsum : ‖∑ χ∈S,χ p*a χ*b χ‖≤Real.sqrt ((N.totient:ℝ)*A)*Real.sqrt ((N.totient:ℝ)*L) := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (g:=fun χ => ‖a χ‖*‖b χ‖) (fun χ _ => ?_)).trans
    · exact (Real.sum_mul_le_sqrt_mul_sqrt S (fun χ => ‖a χ‖) (fun χ => ‖b χ‖)).trans (by gcongr)
    · rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) (norm_nonneg _)
  rw [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
  rw [Real.sqrt_mul hn.le,Real.sqrt_mul hn.le]
  have he := Real.sq_sqrt hn.le
  field_simp; linear_combination (Real.sqrt A*Real.sqrt L)*he

/-- The separated polynomial in the actual Perron contour has a uniform
critical-line bound at every real height and every residue, with the first
factor depending on its Möbius cutoff only through harmonic sums. -/
theorem odd_mellin_critical_bound {N : ℕ} [NeZero N] (R U V M p : ℕ) (hM : 0<M) (t : ℝ) :
    let B := min U M
    let A := ((B/N+1:ℕ):ℝ)*(harmonicPrefix B*(harmonicPrefix R)^3)
    let L := ((M/N+1:ℕ):ℝ)*(2*(Real.log M)^2)
    ‖oddMellinCoefficient (N:=N) R U V M p (criticalFactorPoint t)‖≤2*Real.sqrt A*Real.sqrt L := by
  intro B A L
  let S := oddCharacters N
  let a (χ : Character N) := firstMellinFactor χ R U M (criticalFactorPoint t)
  let b (χ : Character N) := secondMellinFactor χ V M (criticalFactorPoint t)
  have hA : (∑ χ∈S,‖a χ‖^2)≤(N.totient:ℝ)*A := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans
    exact (first_factor_critical_mean (N:=N) R U M t).trans_eq (mul_assoc ..)
  have hB : (∑ χ∈S,‖b χ‖^2)≤(N.totient:ℝ)*L := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans
    exact (second_factor_critical_mean (N:=N) V M hM t).trans_eq (mul_assoc ..)
  exact odd_character_energy_bound S p a b hA hB

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.odd_mellin_critical_bound

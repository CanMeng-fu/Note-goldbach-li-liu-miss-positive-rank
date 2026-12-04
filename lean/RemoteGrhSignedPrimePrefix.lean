import RemoteGrhMellinSynthesis

noncomputable section
open Finset ConditionalGoldbach Complex ArithmeticFunction LiLiuRemotePole LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate
namespace LiLiuRemoteSelberg

def criticalPrimeAtom (n : ℕ) (t : ℝ) := (vonMangoldt n:ℂ)*((n:ℂ)^criticalFactorPoint t)⁻¹

def signedMangoldtPrefix (N p m : ℕ) (t : ℝ) :=
  ∑ n∈Icc 1 m,residueSign N p n*criticalPrimeAtom n t

theorem prime_prefix_synthesis {N : ℕ} [NeZero N] (he : Even N) (hn : 4≤N) (m : ℕ) (S : Finset ℕ)
    (a : ℕ→ℂ) (t : ℝ) :
    (∑ p∈S,a p*signedMangoldtPrefix N p m t)=
      (2/(N.totient:ℂ))*∑ χ∈oddCharacters N,shortCharacterSum S a χ*sharpCriticalPrefix χ⁻¹ m t := by
  let d := 2/(N.totient:ℂ)
  have hsign (p n : ℕ) : residueSign N p n=d*∑ χ∈oddCharacters N,χ p*conj (χ n) :=
    (lemma_3_1_odd_orthogonality N he hn p n).symm
  have hp (χ : Character N) (n : ℕ) : conj (χ n)*criticalPrimeAtom n t=shiftedCoeff χ⁻¹ (line 0 t) n := by
    change star (χ n)*_=_
    rw [MulChar.star_apply']; simp only [criticalPrimeAtom,shiftedCoeff,criticalFactorPoint,line,Complex.ofReal_zero,zero_add,div_eq_mul_inv,mangoldt]; ring
  have hrow (p : ℕ) : signedMangoldtPrefix N p m t=d*∑ χ∈oddCharacters N,χ p*sharpCriticalPrefix χ⁻¹ m t := by
    simp only [signedMangoldtPrefix,hsign,sharpCriticalPrefix,mul_sum,sum_mul]
    rw [sum_comm]; apply sum_congr rfl fun χ _ => sum_congr rfl fun n _ => ?_
    rw [←hp]; ring
  simp only [hrow,shortCharacterSum,mul_sum,sum_mul]
  rw [sum_comm]; apply sum_congr rfl fun χ _ => sum_congr rfl fun p _ => ?_; dsimp only [d]; ring

/-- A signed sharp prime-power prefix in the two reflected classes
has no power loss in the length or modulus after synthesizing short rows. -/
theorem grh_prime_prefix_synthesis {N m : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (hg : GRH N)
    (S : Finset ℕ) (a : ℕ→ℂ) (hS : ∀ p∈S,0<p ∧ 2*p<N ∧ p.Coprime N) {t K : ℝ}
    (hK : 1≤K) (hm : (3*m:ℕ)+1≤Real.exp K) (ht : 34*((N:ℝ)*(|t|+2))≤Real.exp K) :
    ‖∑ p∈S,a p*signedMangoldtPrefix N p m t‖^2≤
      (∑ p∈S,‖a p‖^2)*(2*(sharpMangoldtConstant*K^5)^2) := by
  let B := sharpMangoldtConstant*K^5
  let F (χ : Character N) := if χ∈oddCharacters N then sharpCriticalPrefix χ⁻¹ m t else 0
  have hbound (χ : Character N) : ‖F χ‖^2≤B^2 := by
    by_cases hh : χ∈oddCharacters N
    · simp only [F,ite_eq_left hh]; exact pow_le_pow_left₀ (norm_nonneg _)
        (sharp_mangoldt_log_power hN hg χ⁻¹ (by simpa using odd_character_ne_one χ (mem_filter.mp hh).2) hK hm ht) 2
    · simp [F,hh,sq_nonneg]
  have hsum : (∑ χ : Character N,‖F χ‖^2)≤(N.totient:ℝ)*B^2 := by
    apply (sum_le_sum (fun χ _ => hbound χ)).trans_eq
    have hcard : Fintype.card (Character N)=N.totient := by
      rw [←Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
    simp [hcard]
  rw [prime_prefix_synthesis he hN m]
  have h := short_functional_moment he hN S hS a F hsum
  simpa only [F,mul_ite,mul_zero,sum_ite_of_true (s:=oddCharacters N) (fun χ hχ => hχ)] using h

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prime_prefix_synthesis
#print axioms LiLiuRemoteSelberg.grh_prime_prefix_synthesis

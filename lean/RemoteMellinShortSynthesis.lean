import RemoteBoundedMellinGrid
import RemoteMellinResidueEnergy

noncomputable section
open Finset ConditionalGoldbach Complex MeasureTheory
open scoped ComplexConjugate
namespace LiLiuRemoteSelberg

def shortCharacterSum {N : ℕ} [NeZero N] (S : Finset ℕ) (a : ℕ→ℂ) (χ : Character N) :=
  ∑ p∈S,a p*χ p

theorem short_mellin_synthesis {N : ℕ} [NeZero N] (R U V M : ℕ) (S : Finset ℕ) (a : ℕ→ℂ) (s : ℂ) :
    (∑ p∈S,a p*oddMellinCoefficient (N:=N) R U V M p s)=
      (2/(N.totient:ℂ))*∑ χ∈oddCharacters N,shortCharacterSum S a χ*
        (firstMellinFactor χ R U M s*secondMellinFactor χ V M s) := by
  simp only [oddMellinCoefficient,shortCharacterSum,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl fun χ _ => sum_congr rfl fun p _ => ?_; ring

theorem short_mellin_synthesis_bound {N : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (R U V M : ℕ)
    (S : Finset ℕ) (hS : ∀ p∈S, 0<p ∧ 2*p<N ∧ p.Coprime N) (a : ℕ→ℂ) (s : ℂ) :
    ‖∑ p∈S,a p*oddMellinCoefficient (N:=N) R U V M p s‖^2 ≤
      (∑ p∈S,‖a p‖^2)*((2/(N.totient:ℝ))*∑ χ∈oddCharacters N,‖firstMellinFactor χ R U M s*secondMellinFactor χ V M s‖^2) := by
  let P := shortCharacterSum (N:=N) S a
  let F (χ : Character N) := firstMellinFactor χ R U M s*secondMellinFactor χ V M s
  let d := 2/(N.totient:ℝ)
  have hd : 0≤d := by dsimp [d]; positivity
  have hP : d*(∑ χ∈oddCharacters N,‖P χ‖^2)=∑ p∈S,‖a p‖^2 := by
    have hh := LiLiuRemoteShortGram.odd_character_short_gram N he hN S (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩) a a
    have heq : S.filter (fun n => n.Coprime N)=S := filter_eq_self.mpr (fun p hp => (hS p hp).2.2)
    rw [heq] at hh
    apply Complex.ofReal_injective
    dsimp only [P,d,shortCharacterSum]; push_cast
    simp_rw [←Complex.conj_mul']
    simpa only [mul_comm (starRingEnd ℂ _)] using hh
  rw [short_mellin_synthesis,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_natCast,mul_pow]
  change d^2*‖∑ χ∈oddCharacters N,P χ*F χ‖^2 ≤ (∑ p∈S,‖a p‖^2)*(d*∑ χ∈oddCharacters N,‖F χ‖^2)
  have h1 := norm_sum_le (oddCharacters N) (fun χ => P χ*F χ)
  simp only [norm_mul] at h1
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sum_mul_sq_le_sq_mul_sq ..)
  apply (mul_le_mul_of_nonneg_left h2 (sq_nonneg d)).trans_eq
  rw [←hP]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_mellin_synthesis
#print axioms LiLiuRemoteSelberg.short_mellin_synthesis_bound

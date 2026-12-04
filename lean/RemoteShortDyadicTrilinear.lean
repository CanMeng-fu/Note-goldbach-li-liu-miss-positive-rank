import RemoteCriticalProductMoment

noncomputable section
open Finset ConditionalGoldbach Complex ArithmeticFunction
open scoped ComplexConjugate
namespace LiLiuRemoteSelberg

theorem short_functional_moment {N : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (S : Finset ℕ)
    (hS : ∀ p∈S,0<p ∧ 2*p<N ∧ p.Coprime N) (b : ℕ→ℂ) (F : Character N→ℂ) {E : ℝ}
    (hF : (∑ χ : Character N,‖F χ‖^2)≤(N.totient:ℝ)*E) :
    ‖(2/(N.totient:ℂ))*∑ χ∈oddCharacters N,shortCharacterSum S b χ*F χ‖^2≤
      (∑ p∈S,‖b p‖^2)*(2*E) := by
  let d := 2/(N.totient:ℝ)
  have hd : 0≤d := by dsimp [d]; positivity
  have hφ : (N.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have hP : d*(∑ χ∈oddCharacters N,‖shortCharacterSum S b χ‖^2)=∑ p∈S,‖b p‖^2 := by
    have hg := LiLiuRemoteShortGram.odd_character_short_gram N he hN S (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩) b b
    have hs' : S.filter (fun n => n.Coprime N)=S := filter_eq_self.mpr (fun p hp => (hS p hp).2.2)
    rw [hs'] at hg
    apply Complex.ofReal_injective
    dsimp only [d,shortCharacterSum]; push_cast
    simp_rw [←Complex.conj_mul']
    simpa only [mul_comm (starRingEnd ℂ _)] using hg
  have h₁ := norm_sum_le (oddCharacters N) (fun χ => shortCharacterSum S b χ*F χ)
  simp only [norm_mul] at h₁
  have h₂ := (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans (sum_mul_sq_le_sq_mul_sq ..)
  have h₃ := (sum_le_sum_of_subset_of_nonneg (subset_univ (oddCharacters N)) (fun χ _ _ => sq_nonneg ‖F χ‖)).trans hF
  rw [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_natCast,mul_pow]
  change d^2*(_)^2≤_
  apply (mul_le_mul_of_nonneg_left h₂ (sq_nonneg d)).trans
  rw [sq d,show ∀ x y : ℝ,d*d*(x*y)=(d*x)*(d*y) by intros; ring,hP]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
  apply (mul_le_mul_of_nonneg_left h₃ hd).trans_eq
  dsimp only [d]; field_simp

/-- The bound for all short-prime rows on a dyadic rectangle depends on
their squared coefficient norm, without summing separate row bounds. -/
theorem short_dyadic_trilinear_bound {N R Y W : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (hR : 1≤R) (hY : R^2≤Y) (hW : 0<W) (I J S : Finset ℕ)
    (hI : I⊆Ioc Y (2*Y)) (hJ : J⊆Ioc W (2*W)) (hS : ∀ p∈S,0<p ∧ 2*p<N ∧ p.Coprime N)
    (b : ℕ→ℂ) (t : ℝ) :
    let X := (2*Y)*(2*W)
    ‖(2/(N.totient:ℂ))*∑ χ∈oddCharacters N,shortCharacterSum S b χ*
      (criticalBlockSum I (truncatedMobius R) t χ*criticalBlockSum J vonMangoldt t χ)‖^2≤
      (∑ p∈S,‖b p‖^2)*(2*(((X/N+1:ℕ):ℝ)*(Real.log X*((8*harmonicPrefix R+1)*(2*(Real.log 4+4)))))) := by
  intro X
  apply short_functional_moment he hN S hS
  exact (critical_dyadic_product_moment hR hY hW I J hI hJ t).trans_eq (mul_assoc ..)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_functional_moment
#print axioms LiLiuRemoteSelberg.short_dyadic_trilinear_bound

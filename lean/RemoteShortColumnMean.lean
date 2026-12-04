import RemoteGrhSignedPrimePrefix
import RemoteGlobalPrimeColumns

noncomputable section
open Filter Finset ConditionalGoldbach Complex LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate
namespace LiLiuRemoteSelberg

theorem eventually_full_column_global {D : ℝ} (hD : 1≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, ‖oddSample (longSample N D (line (1/Real.log N) t))‖≤C*heightLog N t := by
  obtain ⟨C,hC,hcol⟩ := eventually_global_large_column (c:=1) zero_lt_one hD
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [hcol,eventually_long_sub_prime_sample hD zero_lt_one,
    eventually_prime_sub_largePrime_sample hD zero_lt_one,eventually_ge_atTop (2:ℕ)] with N hc h₁ h₂ hn
  intro inst he hg t
  let s := line (1/Real.log N) t
  have hσ : 0 ≤ s.re := by simpa only [s,line,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] using div_nonneg zero_le_one (Real.log_natCast_nonneg N)
  have h := (norm_sub_le (oddSample (longSample N D s)-oddSample (primeLongSample N D s))
    (oddSample (largePrimeLongSample N D s)-oddSample (primeLongSample N D s)))
  rw [sub_sub_sub_cancel_right,norm_sub_rev (oddSample (largePrimeLongSample N D s))] at h
  have ht := norm_add_le (oddSample (longSample N D s)-oddSample (largePrimeLongSample N D s)) (oddSample (largePrimeLongSample N D s))
  rw [sub_add_cancel] at ht
  linarith only [ht,h,h₁ inst he s hσ,h₂ inst he s hσ,hc inst he hg t,log_le_heightLog (by omega : 0<N) t]

theorem short_dual_mean {N : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (S : Finset ℕ)
    (hS : ∀ p∈S,0<p ∧ 2*p<N ∧ p.Coprime N) (a : ℕ→ℂ) (F : Character N→ℂ) :
    ‖(2/(N.totient:ℂ))*∑ χ∈oddCharacters N, conj (shortCharacterSum S (fun p => conj (a p)) χ)*F χ‖≤
      Real.sqrt (∑ p∈S,‖a p‖^2)*‖oddSample F‖ := by
  let A (χ : Character N) := shortCharacterSum S (fun p => conj (a p)) χ
  let α : ℝ := 2/(N.totient:ℝ)
  have hα : 0≤α := by dsimp [α]; positivity
  have hroot : ((Real.sqrt α:ℂ))^2=(α:ℂ) := by rw [←Complex.ofReal_pow,Real.sq_sqrt hα]
  have hi : inner ℂ (oddSample A) (oddSample F)=(2/(N.totient:ℂ))*∑ χ∈oddCharacters N,conj (A χ)*F χ := by
    rw [PiLp.inner_apply,←sum_coe_sort (oddCharacters N) (fun χ => conj (A χ)*F χ),mul_sum]
    apply sum_congr rfl fun χ _ => ?_
    change inner ℂ ((Real.sqrt α:ℂ)*A χ.val) ((Real.sqrt α:ℂ)*F χ.val)=_
    rw [RCLike.inner_apply,map_mul,Complex.conj_ofReal,←show (Real.sqrt α:ℂ)^2=2/(N.totient:ℂ) by rw [hroot]; simp [α]]; ring
  have hsq : ‖oddSample A‖^2=∑ p∈S,‖a p‖^2 := by
    rw [oddSample_norm_sq]; apply Complex.ofReal_injective
    have h := LiLiuRemoteShortGram.odd_character_short_gram N he hN S (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩)
      (fun p => conj (a p)) (fun p => conj (a p))
    rw [filter_eq_self.mpr (fun p hp => (hS p hp).2.2)] at h
    dsimp only [A,shortCharacterSum]; push_cast
    simp_rw [←Complex.conj_mul']; simp only [Complex.conj_conj] at h
    simpa only [mul_comm (starRingEnd ℂ _)] using h
  change ‖(2/(N.totient:ℂ))*∑ χ∈oddCharacters N,conj (A χ)*F χ‖≤_
  rw [←hi,←hsq,Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm ..

def shortRowSymbol (N : ℕ) (S : Finset ℕ) (a : ℕ→ℂ) (n : ℕ) :=
  ∑ p∈S,a p*residueSign N p n

theorem short_column_synthesis {N : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (S T : Finset ℕ)
    (a f : ℕ→ℂ) :
    (∑ n∈T,shortRowSymbol N S a n*f n)=
      (2/(N.totient:ℂ))*∑ χ∈oddCharacters N,conj (shortCharacterSum S (fun p => conj (a p)) χ)*(∑ n∈T,f n*χ n) := by
  have hsign (p n : ℕ) : residueSign N p n=(2/(N.totient:ℂ))*∑ χ∈oddCharacters N,conj (χ p)*χ n := by
    have hh := congrArg (starRingEnd ℂ) (lemma_3_1_odd_orthogonality N he hN p n)
    change conj (_*_) = conj (residueSign N p n) at hh
    have hr : conj (residueSign N p n)=residueSign N p n := by unfold residueSign; split_ifs <;> norm_num
    simpa only [hr,map_mul,map_div₀,map_ofNat,map_natCast,map_sum,Complex.conj_conj] using hh.symm
  simp only [shortRowSymbol,hsign,shortCharacterSum,map_sum,map_mul,Complex.conj_conj,mul_sum,sum_mul]
  conv_lhs => enter [2,n]; rw [sum_comm]
  rw [sum_comm]; apply sum_congr rfl fun χ _ => ?_
  apply sum_congr rfl fun n _ => sum_congr rfl fun p _ => ?_; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_full_column_global
#print axioms LiLiuRemoteSelberg.short_dual_mean
#print axioms LiLiuRemoteSelberg.short_column_synthesis

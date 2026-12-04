import RemoteGrhMangoldtScale
import RemoteShortDyadicTrilinear

noncomputable section
open Finset ConditionalGoldbach Complex ArithmeticFunction LiLiuRemotePole
open scoped ComplexConjugate
namespace LiLiuRemoteSelberg

theorem second_factor_sharp_prefix {N : ℕ} (χ : Character N) (V M : ℕ) (t : ℝ) :
    secondMellinFactor χ V M (criticalFactorPoint t)=
      sharpCriticalPrefix χ⁻¹ M t-sharpCriticalPrefix χ⁻¹ (min V M) t := by
  let f (n : ℕ) := shiftedCoeff χ⁻¹ (line 0 t) n
  have hrow (n : ℕ) : (vonMangoldt n:ℂ)*conj (χ n)*((n:ℂ)^(criticalFactorPoint t))⁻¹=f n := by
    change (vonMangoldt n:ℂ)*star (χ n)*_=_
    rw [MulChar.star_apply']; simp [f,shiftedCoeff,mangoldt,criticalFactorPoint,line,div_eq_mul_inv]
  have he : (Icc 1 M).filter (fun n => n≤V)= Icc 1 (min V M) := by ext n; simp [mem_Icc]; omega
  simp only [secondMellinFactor,hrow,sharpCriticalPrefix]
  change (∑ n∈Icc 1 M, (if V<n then f n else 0))=(∑ n∈Icc 1 M,f n)-∑ n∈Icc 1 (min V M),f n
  rw [←he,sum_filter,←sum_sub_distrib]
  exact sum_congr rfl fun n _ => by by_cases h : V<n <;> simp [h,not_lt.mp,show n≤V ↔ ¬ V<n by omega]

theorem grh_second_factor_bound {N M : ℕ} [NeZero N] (hN : 4≤N) (hg : GRH N)
    (χ : Character N) (hχ : χ∈oddCharacters N) (V : ℕ) {t K : ℝ} (hK : 1≤K)
    (hm : (3*M:ℕ)+1≤Real.exp K) (ht : 34*((N:ℝ)*(|t|+2))≤Real.exp K) :
    ‖secondMellinFactor χ V M (criticalFactorPoint t)‖≤2*sharpMangoldtConstant*K^5 := by
  have hne : χ⁻¹≠1 := inv_ne_one.mpr (odd_character_ne_one χ (mem_filter.mp hχ).2)
  rw [second_factor_sharp_prefix]
  have hle : (3*min V M:ℕ)≤3*M := Nat.mul_le_mul_left _ (min_le_right _ _)
  have hm' : ((3*min V M:ℕ):ℝ)+1≤Real.exp K := (add_le_add (Nat.cast_le.mpr hle) le_rfl).trans hm
  exact (norm_sub_le ..).trans ((add_le_add (sharp_mangoldt_log_power hN hg _ hne hK hm ht)
    (sharp_mangoldt_log_power hN hg _ hne hK hm' ht)).trans_eq (by ring))

/-- All short primes may be synthesized jointly. Local GRH removes
the length-over-conductor factor for the entire Mangoldt polynomial. -/
theorem grh_short_mellin_synthesis {N M : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (hg : GRH N)
    (R U V : ℕ) (S : Finset ℕ) (a : ℕ→ℂ) (hS : ∀ p∈S,0<p ∧ 2*p<N ∧ p.Coprime N)
    {t K : ℝ} (hK : 1≤K) (hm : (3*M:ℕ)+1≤Real.exp K) (ht : 34*((N:ℝ)*(|t|+2))≤Real.exp K) :
    let D := min U M
    let E := ((D/N+1:ℕ):ℝ)*(harmonicPrefix D*(harmonicPrefix R)^3)
    let B := 2*sharpMangoldtConstant*K^5
    ‖∑ p∈S,a p*oddMellinCoefficient (N:=N) R U V M p (criticalFactorPoint t)‖^2≤
      (∑ p∈S,‖a p‖^2)*(2*(E*B^2)) := by
  intro D E B
  let A (χ : Character N) := firstMellinFactor χ R U M (criticalFactorPoint t)
  let Z (χ : Character N) := secondMellinFactor χ V M (criticalFactorPoint t)
  apply (short_mellin_synthesis_bound he hN R U V M S hS a (criticalFactorPoint t)).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
  have hA : (∑ χ∈oddCharacters N,‖A χ‖^2)≤(N.totient:ℝ)*E := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans
    exact (first_factor_critical_mean (N:=N) R U M t).trans_eq (mul_assoc ..)
  have hF : (∑ χ∈oddCharacters N,‖A χ*Z χ‖^2)≤(N.totient:ℝ)*E*B^2 := by
    apply (sum_le_sum (g:=fun χ => ‖A χ‖^2*B^2) (fun χ hχ => ?_)).trans
    · rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    · rw [norm_mul,mul_pow]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (grh_second_factor_bound hN hg χ hχ V hK hm ht) 2) (sq_nonneg _)
  have hφ : (N.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  apply (mul_le_mul_of_nonneg_left hF (by positivity : 0≤2/(N.totient:ℝ))).trans_eq
  field_simp

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.second_factor_sharp_prefix
#print axioms LiLiuRemoteSelberg.grh_second_factor_bound
#print axioms LiLiuRemoteSelberg.grh_short_mellin_synthesis

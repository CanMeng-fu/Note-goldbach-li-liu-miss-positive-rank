import RemoteMobiusHarmonicEnergy
import RemoteMellinCharacterSieve

noncomputable section
open Finset ArithmeticFunction ConditionalGoldbach Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def criticalFactorPoint (t : ℝ) : ℂ := (1/2:ℂ)+(t:ℂ)*I

theorem critical_term_sq {n : ℕ} (hn : 0<n) (a t : ℝ) :
    ‖(a:ℂ)*((n:ℂ)^(criticalFactorPoint t))⁻¹‖^2=a^2*(n:ℝ)⁻¹ := by
  have hh := Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn : (0:ℝ)<n) (criticalFactorPoint t)
  have he : (criticalFactorPoint t).re=1/2 := by simp [criticalFactorPoint]
  have hnorm : ‖(n:ℂ)^(criticalFactorPoint t)‖=Real.sqrt n := by simpa only [he,←Real.sqrt_eq_rpow,Complex.ofReal_natCast] using hh
  rw [norm_mul,norm_inv,hnorm,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem first_factor_critical_mean {N : ℕ} [NeZero N] (R U M : ℕ) (t : ℝ) :
    let B := min U M
    (∑ χ : Character N,‖firstMellinFactor χ R U M (criticalFactorPoint t)‖^2)≤
      (N.totient:ℝ)*((B/N+1:ℕ):ℝ)*(harmonicPrefix B*(harmonicPrefix R)^3) := by
  intro B
  let S := (Icc 1 M).filter (fun i => R < i ∧ i ≤ U)
  let a (i : ℕ) := (truncatedMobius R i:ℂ)*((i:ℂ)^(criticalFactorPoint t))⁻¹
  have hsub : S⊆Icc 1 B := by
    intro i hi
    obtain ⟨hi₁,_,hi₂⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi₁).1,le_min hi₂ (mem_Icc.mp hi₁).2⟩
  have he (χ : Character N) : firstMellinFactor χ R U M (criticalFactorPoint t)=∑ i∈S,conj (χ i)*a i := by
    rw [firstMellinFactor,←sum_filter]
    apply sum_congr rfl fun i _ => ?_; dsimp only [a]; ring
  simp_rw [he]
  apply (character_synthesis_mean S (fun i hi => (mem_Icc.mp (hsub hi)).2) a).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsq (i : ℕ) (hi : i∈S) : ‖a i‖^2=(truncatedMobius R i)^2*(i:ℝ)⁻¹ :=
    critical_term_sq (mem_Icc.mp (hsub hi)).1 _ _
  rw [sum_congr rfl hsq]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (truncated_mobius_harmonic_energy R B)

theorem second_factor_critical_mean {N : ℕ} [NeZero N] (V M : ℕ) (hM : 0<M) (t : ℝ) :
    (∑ χ : Character N,‖secondMellinFactor χ V M (criticalFactorPoint t)‖^2)≤
      (N.totient:ℝ)*((M/N+1:ℕ):ℝ)*(2*(Real.log M)^2) := by
  let S := (Icc 1 M).filter (fun j => V<j)
  let b (j : ℕ) := (vonMangoldt j:ℂ)*((j:ℂ)^(criticalFactorPoint t))⁻¹
  have hS (j : ℕ) (hj : j∈S) : 0<j ∧ j≤M := mem_Icc.mp (mem_filter.mp hj).1
  have he (χ : Character N) : secondMellinFactor χ V M (criticalFactorPoint t)=∑ j∈S,conj (χ j)*b j := by
    rw [secondMellinFactor,←sum_filter]
    apply sum_congr rfl fun j _ => ?_; dsimp only [b]; ring
  simp_rw [he]
  apply (character_synthesis_mean S (fun j hj => (hS j hj).2) b).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh (j : ℕ) (hj : j∈S) : ‖b j‖^2≤Real.log M*(mangoldt j/j) := by
    rw [show ‖b j‖^2=(vonMangoldt j)^2*(j:ℝ)⁻¹ from critical_term_sq (hS j hj).1 _ _]
    have hlog := vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (hS j hj).1) (Nat.cast_le.mpr (hS j hj).2))
    change _ ≤ Real.log M*(vonMangoldt j/j)
    calc
      _ = vonMangoldt j*(vonMangoldt j/j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
  apply (sum_le_sum hh).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (LiLiuRemoteShortGram.mangoldt_harmonic_le hM S hS) (Real.log_natCast_nonneg _)).trans_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.first_factor_critical_mean
#print axioms LiLiuRemoteSelberg.second_factor_critical_mean

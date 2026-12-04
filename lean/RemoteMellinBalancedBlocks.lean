import RemoteMobiusFiniteMean
import RemoteCriticalBilinearBound

noncomputable section
open Finset ConditionalGoldbach ArithmeticFunction Complex
open scoped ComplexConjugate
namespace LiLiuRemoteSelberg

theorem mangoldt_dyadic_energy {W : ℕ} (hW : 0<W) :
    (∑ n∈Ioc W (2*W),(vonMangoldt n)^2*(n:ℝ)⁻¹)≤2*(Real.log 4+4)*Real.log (2*W:ℕ) := by
  let S := Ioc W (2*W)
  have hWr : (0:ℝ)<W := Nat.cast_pos.mpr hW
  let B := Real.log (2*W:ℕ)
  have hB : 0≤B := Real.log_natCast_nonneg _
  have hsub : S⊆Icc 1 (2*W) := fun n hn => mem_Icc.mpr ⟨(Nat.zero_le W).trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  have hsum : (∑ n∈S,vonMangoldt n)≤(Real.log 4+4)*(2*W:ℕ) := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans
    change (∑ n∈Icc 1 (2*W),mangoldt n)≤_; rw [mangoldt_partialSum_eq_psi]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
  have hterms (n : ℕ) (hn : n∈S) : (vonMangoldt n)^2*(n:ℝ)⁻¹ ≤ (B/W)*vonMangoldt n := by
    have hlog := vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp (hsub hn)).1) (Nat.cast_le.mpr (mem_Ioc.mp hn).2))
    have hinv := inv_anti₀ hWr (Nat.cast_le.mpr (mem_Ioc.mp hn).1.le)
    calc
      _ = vonMangoldt n*(vonMangoldt n*(n:ℝ)⁻¹) := by ring
      _ ≤ vonMangoldt n*(B*(W:ℝ)⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul hlog hinv (by positivity) hB) vonMangoldt_nonneg
      _ = _ := by ring
  apply (sum_le_sum hterms).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left hsum (div_nonneg hB hWr.le)).trans_eq
  change B/(W:ℝ)*((Real.log 4+4)*(2*W:ℕ))=2*(Real.log 4+4)*B
  rw [Nat.cast_mul,Nat.cast_ofNat]; field_simp

def criticalBlockSum {N : ℕ} [NeZero N] (I : Finset ℕ) (a : ℕ→ℝ) (t : ℝ) (χ : Character N) :=
  ∑ n∈I,conj (χ n)*((a n:ℂ)*((n:ℂ)^(criticalFactorPoint t))⁻¹)

/-- One dyadic rectangle of the true factor polynomial has logarithmic
cost when both lengths lie below the conductor and Y is at least R².
Both factor sets may additionally be restricted inside their intervals. -/
theorem critical_dyadic_factor_bound {N R Y W : ℕ} [NeZero N] (hR : 1≤R) (hY : R^2≤Y) (hW : 0<W)
    (I J : Finset ℕ) (hI : I⊆Ioc Y (2*Y)) (hJ : J⊆Ioc W (2*W)) (p : ℕ) (t : ℝ) :
    let A := ((2*Y/N+1:ℕ):ℝ)*(8*harmonicPrefix R+1)
    let B := ((2*W/N+1:ℕ):ℝ)*(2*(Real.log 4+4)*Real.log (2*W:ℕ))
    ‖(2/(N.totient:ℂ))*∑ χ∈oddCharacters N,χ p*criticalBlockSum I (truncatedMobius R) t χ*
      criticalBlockSum J vonMangoldt t χ‖≤2*Real.sqrt A*Real.sqrt B := by
  intro A B
  have energy (S : Finset ℕ) (L : ℕ) (a : ℕ→ℝ) (V : ℝ) (hsub : S⊆Ioc L (2*L))
      (hbound : (∑ n∈Ioc L (2*L),(a n)^2*(n:ℝ)⁻¹)≤V) :
      (∑ χ∈oddCharacters N,‖criticalBlockSum S a t χ‖^2)≤(N.totient:ℝ)*(((2*L/N+1:ℕ):ℝ)*V) := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans
    apply (character_synthesis_mean S (fun n hn => (mem_Ioc.mp (hsub hn)).2) (fun n => (a n:ℂ)*((n:ℂ)^(criticalFactorPoint t))⁻¹)).trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_congr rfl (fun n hn => critical_term_sq ((Nat.zero_le L).trans_lt (mem_Ioc.mp (hsub hn)).1) _ _)]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hbound
  exact odd_character_energy_bound (oddCharacters N) p _ _
    (energy I Y (truncatedMobius R) _ hI (truncated_mobius_dyadic_energy hR hY))
    (energy J W vonMangoldt _ hJ (mangoldt_dyadic_energy hW))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.mangoldt_dyadic_energy
#print axioms LiLiuRemoteSelberg.critical_dyadic_factor_bound

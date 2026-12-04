import SignedShiftSieve
import ConditionalGoldbach.Definitions.Arithmetic

noncomputable section
open Finset ConditionalGoldbach Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

/-- On a polynomially bounded cell, the two logarithms in the prime weights
cancel the sieve denominator. Both estimates hold with the same threshold
for translated and reflected pairs, also after restricting the summation. -/
theorem low_sieve_cell :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, 2 ≤ B → ∀ b d : ℕ, 0 < d → 2 ∣ d → b+B+d ≤ B^6 →
      ∀ g : ℕ → ℕ, (g = (fun m => m+d) ∨ g = (fun m => d-m)) →
        let T := (Ico b (b+B)).filter (fun m => m.Prime ∧ (g m).Prime)
        let bound := 148104*(B:ℝ)*CentralSelberg.singular d
        (∑ m ∈ T, mangoldt m*mangoldt (g m)) ≤ bound ∧
        ∀ S : Finset ℕ, S ⊆ T → ∀ u v : ℝ, 0 < u → 0 < v →
          (∀ m ∈ S, u ≤ (m:ℝ) ∧ v ≤ (g m:ℝ)) →
          (∑ m ∈ S, mangoldt m*mangoldt (g m)/(Real.sqrt m*Real.sqrt (g m))) ≤
            bound/(Real.sqrt u*Real.sqrt v) := by
  obtain ⟨B₀,hsieve⟩ := LiLiuSignedShiftSieve.weighted_shifted_cell
  refine ⟨B₀,?_⟩
  intro B hB hB2 b d hd he hpoly g hg T bound
  have hlog : 0 < Real.log (B:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hslog : 0 ≤ Real.log (b+B+d:ℕ) := Real.log_natCast_nonneg _
  have hpoly' : ((b+B+d:ℕ):ℝ) ≤ (B:ℝ)^6 := by exact_mod_cast hpoly
  have hsize : Real.log (b+B+d:ℕ) ≤ 6*Real.log B := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by exact_mod_cast (by omega : 0 < b+B+d)) hpoly'
  have hsing : 0 ≤ CentralSelberg.singular d := by
    linarith only [CentralSelberg.singular_one_le d]
  have hs := hsieve B hB d b hd he
  have hraw : (∑ m ∈ T, Real.log m * Real.log (g m)) ≤
      4114*(B:ℝ)*CentralSelberg.singular d/(Real.log B)^2 * (Real.log (b+B+d:ℕ))^2 := by
    rcases hg with rfl | rfl
    · exact hs.1
    · exact hs.2
  have hmass : (∑ m ∈ T, mangoldt m*mangoldt (g m)) ≤ bound := calc
    _ = ∑ m ∈ T, Real.log m * Real.log (g m) := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨hm₁,hm₂⟩ := (mem_filter.mp hm).2
      rw [show mangoldt m = Real.log m from ArithmeticFunction.vonMangoldt_apply_prime hm₁,
        show mangoldt (g m) = Real.log (g m) from ArithmeticFunction.vonMangoldt_apply_prime hm₂]
    _ ≤ _ := hraw
    _ ≤ 4114*(B:ℝ)*CentralSelberg.singular d/(Real.log B)^2 * (6*Real.log B)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hslog hsize 2) (by positivity)
    _ = bound := by dsimp [bound]; field_simp; ring
  refine ⟨hmass,?_⟩
  intro S hST u v hu hv hlow
  have hden : 0 < Real.sqrt u*Real.sqrt v := mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  calc
    _ ≤ ∑ m ∈ S, mangoldt m*mangoldt (g m)/(Real.sqrt u*Real.sqrt v) := by
      apply sum_le_sum
      intro m hm
      have h := hlow m hm
      apply div_le_div_of_nonneg_left
        (mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (ArithmeticFunction.vonMangoldt_nonneg))
        hden
      exact mul_le_mul (Real.sqrt_le_sqrt h.1) (Real.sqrt_le_sqrt h.2) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    _ = (∑ m ∈ S, mangoldt m*mangoldt (g m))/(Real.sqrt u*Real.sqrt v) := (sum_div ..).symm
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact (sum_le_sum_of_subset_of_nonneg hST fun _ _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg).trans hmass

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_sieve_cell

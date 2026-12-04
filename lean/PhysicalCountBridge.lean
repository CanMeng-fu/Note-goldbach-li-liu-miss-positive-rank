import ConditionalGoldbach.Definitions.Arithmetic
import ConditionalGoldbach.Definitions.Weights
import LiLiuActualMirrorRank

namespace LiLiuPhysicalCountBridge

open Finset MeasureTheory LiLiuPositiveRank ArithmeticFunction

theorem count_agrees (N : ℕ) (f : ℝ → ℝ) : ConditionalGoldbach.goldbach N f =
    (∑ m ∈ (Ico 1 N).filter (fun m => Nat.Coprime m N),
      vonMangoldt m * vonMangoldt (N-m) * f ((m : ℝ)/N) *
      f (((N-m : ℕ) : ℝ)/N)) / N := by
  classical
  unfold ConditionalGoldbach.goldbach
  rw [div_eq_inv_mul, ← Finset.sum_filter]
  congr 2
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · intro h
    exact ⟨⟨by omega, h.2.2.1⟩, (Nat.coprime_mul_iff_left.mp h.2.2.2).1⟩
  · rintro ⟨⟨h1,h2⟩,hc⟩
    exact ⟨by omega, by omega, h2, Nat.coprime_mul_iff_left.mpr
      ⟨hc, (Nat.coprime_self_sub_left h2.le).mpr hc⟩⟩

theorem mass_agrees {r : ℕ} (hr : 0 < r) (x : Fin (2*r) → ℝ) :
    ConditionalGoldbach.weightMass (mirrorTest r x) =
    ∫ u : ℝ, mirrorTest r x u * mirrorTest r x (1-u) := by
  simp only [mirrorTest_reflect, ← sq, ConditionalGoldbach.weightMass,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have ho : u ∉ Set.Icc (3/8 : ℝ) (5/8) := by
    intro h
    exact hu ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [mirrorTest_eq_zero_of_outside hr x ho]

theorem form_agrees (N : ℕ) {r : ℕ} (hr : 0 < r) (x : Fin (2*r) → ℝ) :
    ConditionalGoldbach.weightMass (mirrorTest r x) * ConditionalGoldbach.singularSeries N -
      ConditionalGoldbach.goldbach N (mirrorTest r x) =
      mirrorPhysicalForm N r (ConditionalGoldbach.singularSeries N) x := by
  rw [mass_agrees hr, count_agrees]
  unfold mirrorPhysicalForm
  ring

end LiLiuPhysicalCountBridge

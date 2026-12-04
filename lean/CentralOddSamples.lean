import CentralOddMass
import LiLiuMirrorPolarization
import RemotePrimeSamples

namespace LiLiuCentralOddSamples

open LiLiuResidueSquares LiLiuCentralOddDiagonal LiLiuPositiveRank
open GoldbachSpectral435 Finset Filter MeasureTheory

private noncomputable def residueCoord (N r : ℕ) (a : ZMod N) :
    (Fin (2*r) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := residueSample N N (mirrorTest r x) a
  map_add' x y := by
    unfold residueSample
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    split <;> simp [sampleValue, mirrorTest_add_coeff, mul_add, add_div, *]
  map_smul' c x := by
    unfold residueSample
    rw [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    split <;> simp [sampleValue, mirrorTest_smul_coeff, *]
    ring

/-- The signed difference of the two opposite residue samples in a mirror direction. -/
noncomputable def oddSampleMap (N r : ℕ) :
    (Fin (2*r) → ℝ) →ₗ[ℝ] (ZMod N → ℝ) :=
  LinearMap.pi fun a => residueCoord N r a - residueCoord N r (-a)

theorem oddSampleMap_apply (N r : ℕ) (x : Fin (2*r) → ℝ) (a : ZMod N) :
    oddSampleMap N r x a =
      residueSample N N (mirrorTest r x) a - residueSample N N (mirrorTest r x) (-a) := rfl

theorem oddSampleMap_vanishes {N r : ℕ} (x : Fin (2*r) → ℝ) (a : ZMod N) (ha : ¬ IsUnit a) :
    oddSampleMap N r x a = 0 := by
  have hn : ¬ IsUnit (-a) := fun h => ha (by simpa using h.neg)
  rw [oddSampleMap_apply, residueSample_of_not_isUnit _ ha, residueSample_of_not_isUnit _ hn,
    sub_zero]

/-- Positivity on the coefficient unit sphere makes the entire linear sample map injective. -/
theorem injective_of_positive_oddGram {N r : ℕ} [NeZero N]
    (hpos : ∀ x : Fin (2*r) → ℝ, (∑ i, x i^2) = 1 → 0 < oddGram N (mirrorTest r x)) :
    Function.Injective (oddSampleMap N r) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  change oddSampleMap N r x = 0 at hx
  by_contra hn
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let S := ∑ i, x i^2
  have hS : 0 < S := Finset.sum_pos' (fun i _ => sq_nonneg (x i))
    ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  let c := (Real.sqrt S)⁻¹
  have hunit : (∑ i, (c • x) i ^ 2) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, c, inv_pow]
    change (Real.sqrt S ^ 2)⁻¹ * S = 1
    rw [Real.sq_sqrt hS.le, inv_mul_cancel₀ hS.ne']
  have hz : oddSampleMap N r (c • x) = 0 := by rw [map_smul, hx, smul_zero]
  have hG := hpos _ hunit
  change 0 < (1/2 : ℝ) * ∑ a : ZMod N, (oddSampleMap N r (c • x) a)^2 at hG
  simp [hz] at hG

/-- All the real mirror coefficients can be recovered from at most 2r distinct
prime samples above any prescribed bound, simultaneously for all directions. -/
theorem eventually_injective_remote_samples :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2) * singularSeries N / (32*k) →
      ∀ r : ℕ, 0 < r → r ≤ k → Function.Injective (oddSampleMap N r) ∧
      ∀ B : ℕ, ∃ (l : ℕ) (p : Fin l → ℕ), l ≤ 2*r ∧ Function.Injective p ∧
        (∀ i, B < p i ∧ (p i).Prime ∧ (p i).Coprime N) ∧
        Function.Injective (fun x : Fin (2*r) → ℝ => fun i : Fin l =>
          oddSampleMap N r x (p i : ZMod N)) := by
  filter_upwards [LiLiuCentralOddMass.eventually_oddGram_log_lower, eventually_gt_atTop (1 : ℕ)]
    with N hGram hN
  intro instN k hm r hr hrk
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hJ : Function.Injective (oddSampleMap N r) := injective_of_positive_oddGram fun x hx =>
    (mul_pos (div_pos mirrorDiagonalConstant_pos (by norm_num)) hlog).trans_le
      (hGram hm r hr hrk x hx)
  exact ⟨hJ, fun B => LiLiuRemotePrimeSamples.exists_injective_prime_samples
    (oddSampleMap N r) hJ (fun x a => oddSampleMap_vanishes x a) B⟩

end LiLiuCentralOddSamples

#print axioms LiLiuCentralOddSamples.injective_of_positive_oddGram
#print axioms LiLiuCentralOddSamples.eventually_injective_remote_samples

import ResidueSquares

namespace LiLiuRemoteSamples

open Finset GoldbachSpectral435 GoldbachSpectral435.FiniteDiscrepancy LiLiuResidueSquares

noncomputable section

/-- Real polarization of @RaymondVoldemortFu's arithmetic contribution. -/
def mixedArithmetic (N M : ℕ) (f g : ℝ → ℝ) : ℝ :=
  ((arithmetic N M (f + g)).re - (arithmetic N M (f - g)).re) / 4

/-- Real polarization of the signed singular-series model. -/
def mixedModel (N d : ℕ) (f g : ℝ → ℝ) : ℝ :=
  ((continuousModel N d (f + g)).re - (continuousModel N d (f - g)).re) / 4

private theorem sample_add (M n : ℕ) (f g : ℝ → ℝ) :
    sampleValue M n (f + g) = sampleValue M n f + sampleValue M n g := by
  simp only [sampleValue, Pi.add_apply, mul_add, add_div]

private theorem sample_sub (M n : ℕ) (f g : ℝ → ℝ) :
    sampleValue M n (f - g) = sampleValue M n f - sampleValue M n g := by
  simp only [sampleValue, Pi.sub_apply, mul_sub, sub_div]

private theorem residue_add (N M : ℕ) (f g : ℝ → ℝ) (a : ZMod N) :
    residueSample N M (f + g) a = residueSample N M f a + residueSample N M g a := by
  classical
  unfold residueSample
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  split_ifs <;> simp [sample_add]

private theorem residue_sub (N M : ℕ) (f g : ℝ → ℝ) (a : ZMod N) :
    residueSample N M (f - g) a = residueSample N M f a - residueSample N M g a := by
  classical
  unfold residueSample
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  split_ifs <;> simp [sample_sub]

private theorem sum_square_polarization {ι : Type*} (s : Finset ι) (F G : ι → ℝ) :
    (∑ a ∈ s, (F a + G a)^2) - (∑ a ∈ s, (F a - G a)^2) =
      4 * ∑ a ∈ s, F a * G a := by
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

/-- Polarization leaves a product of odd residue sums minus the sample diagonal. -/
theorem mixedArithmetic_eq_residue_products (N M : ℕ) [NeZero N] (f g : ℝ → ℝ) :
    mixedArithmetic N M f g =
      (1 / 2 : ℝ) * (∑ a : ZMod N,
        (residueSample N M f a - residueSample N M f (-a)) *
        (residueSample N M g a - residueSample N M g (-a))) -
      ∑ m ∈ (range M).filter (fun m => m.Coprime N), sampleValue M m f * sampleValue M m g := by
  classical
  let F := fun a : ZMod N => residueSample N M f a - residueSample N M f (-a)
  let G := fun a : ZMod N => residueSample N M g a - residueSample N M g (-a)
  have hplus (a : ZMod N) : residueSample N M (f + g) a - residueSample N M (f + g) (-a) =
      F a + G a := by simp only [F, G, residue_add]; ring
  have hminus (a : ZMod N) : residueSample N M (f - g) a - residueSample N M (f - g) (-a) =
      F a - G a := by simp only [F, G, residue_sub]; ring
  let s := (range M).filter (fun m => m.Coprime N)
  have hodd := sum_square_polarization univ F G
  have hdiag := sum_square_polarization s (fun m => sampleValue M m f) (fun m => sampleValue M m g)
  unfold mixedArithmetic
  rw [arithmetic_re_eq_residue_squares, arithmetic_re_eq_residue_squares]
  simp only [hplus, hminus, sample_add, sample_sub]
  change ((1 / 2 * _ - ∑ m ∈ s, (sampleValue M m f + sampleValue M m g)^2) -
    (1 / 2 * _ - ∑ m ∈ s, (sampleValue M m f - sampleValue M m g)^2)) / 4 =
      1 / 2 * (∑ a, F a * G a) - ∑ m ∈ s, sampleValue M m f * sampleValue M m g
  linarith only [hodd, hdiag]

/-- When the remote sample is confined to a single coprime index and the two
sample supports are disjoint, only the two oriented residue classes remain. -/
theorem mixedArithmetic_single {N M p : ℕ} [NeZero N] (f g : ℝ → ℝ)
    (hp : p ∈ range M) (hc : p.Coprime N)
    (hremote : ∀ n ∈ range M, n ≠ p → sampleValue M n g = 0)
    (hdisjoint : ∀ n ∈ range M, sampleValue M n f * sampleValue M n g = 0) :
    mixedArithmetic N M f g = sampleValue M p g *
      (residueSample N M f (p : ZMod N) - residueSample N M f (-(p : ZMod N))) := by
  classical
  let F := fun a : ZMod N => residueSample N M f a - residueSample N M f (-a)
  let w := sampleValue M p g
  have hF (a : ZMod N) : F (-a) = -F a := by dsimp [F]; rw [neg_neg]; ring
  have hg (a : ZMod N) : residueSample N M g a = if (p : ZMod N) = a then w else 0 := by
    unfold residueSample
    rw [sum_eq_single_of_mem p hp]
    · by_cases e : (p : ZMod N) = a
      · rw [ite_eq_left ⟨hc, e⟩, ite_eq_left e]
      · rw [ite_eq_right (fun h => e h.2), ite_eq_right e]
    · intro b hb hbp
      simp [hremote b hb hbp]
  have hdiag : (∑ n ∈ (range M).filter (fun n => n.Coprime N),
      sampleValue M n f * sampleValue M n g) = 0 :=
    sum_eq_zero fun n hn => hdisjoint n (mem_filter.mp hn).1
  rw [mixedArithmetic_eq_residue_products, hdiag, sub_zero]
  change (1 / 2 : ℝ) * (∑ a : ZMod N, F a *
    (residueSample N M g a - residueSample N M g (-a))) = w * F p
  simp_rw [hg, ← neg_eq_iff_eq_neg (a := (p : ZMod N)), mul_sub, mul_ite, mul_zero]
  rw [sum_sub_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true, hF]
  ring

end

end LiLiuRemoteSamples

#print axioms LiLiuRemoteSamples.mixedArithmetic_single

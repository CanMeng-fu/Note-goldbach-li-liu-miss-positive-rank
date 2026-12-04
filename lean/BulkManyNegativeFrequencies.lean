import BulkNegativeFrequencySet
import BulkShiftedFrequencyGrid

noncomputable section
open Finset Filter MeasureTheory Set
open scoped Classical
set_option maxRecDepth 6000

namespace LiLiuBulkMass

/-- At the original modulus a single translated N-point additive grid
contains at least k distinct frequencies with substantial negative real part.
These are statements about the central prime sum on the minor arcs. -/
theorem eventually_many_negative_frequencies :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      ∃ v∈Icc (0:ℝ) 1, max 1 ⌊(Real.log N)^2⌋₊ ≤
        ((range N).filter (fun j : ℕ => ((j:ℝ)+v)/N∈negativeMinorSet N)).card := by
  let C : ℝ := 147456*(2:ℝ)^126
  have hC : 0 < C := by dsimp [C]; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_negative_minor_measure,hl.eventually_ge_atTop (max 1 (2*C)),
    eventually_ge_atTop (2:ℕ)] with N h hlarge hN
  intro hf
  let L := Real.log N
  let E := negativeMinorSet N
  have hL : 1 ≤ L := (le_max_left ..).trans hlarge
  have hL' : 2*C ≤ L := (le_max_right ..).trans hlarge
  have hs := (show frozenSmall N → (Real.log N)^62 <
    (147456*(2:ℝ)^126*(N:ℝ))*volume.real (negativeMinorSet N) from h) hf
  change L^62 < C*(N:ℝ)*volume.real E at hs
  have hp : 0 < volume.real E := by
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ C*(N:ℝ)) hneg))
      ((pow_nonneg (zero_le_one.trans hL) 62).trans_lt hs)
  have hu : E ⊆ Set.Ioc 0 1 := inter_subset_left
  obtain ⟨v,hv,hcard⟩ := exists_shifted_frequency_hits (E:=E) (negativeMinorSet_measurable N)
    hu hp (M:=N) (by omega)
  refine ⟨v,hv,(Nat.cast_le (α:=ℝ)).mp (?_ : ((max 1 ⌊L^2⌋₊:ℕ):ℝ) ≤ _)⟩
  have hprice : (2*C)*L^2 ≤ L^62 := by
    calc
      _ ≤ L*L^2 := mul_le_mul_of_nonneg_right hL' (sq_nonneg _)
      _ = L^3 := by ring
      _ ≤ L^62 := pow_le_pow_right₀ hL (by decide)
  have hcount : L^2 ≤ (N:ℝ)*volume.real E/2 := by
    apply (mul_le_mul_iff_right₀ (show 0<2*C by positivity)).mp
    exact (hprice.trans hs.le).trans_eq (by ring)
  refine le_trans ?_ (hcount.trans hcard)
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (one_le_pow₀ hL) (Nat.floor_le (sq_nonneg _))

end LiLiuBulkMass

#print axioms LiLiuBulkMass.eventually_many_negative_frequencies

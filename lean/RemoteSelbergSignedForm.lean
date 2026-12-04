import KernelPositiveIndex
import LiLiuEvaluationRank
import RemoteRieszCharacterGram

noncomputable section
open LiLiuKernelIndex LiLiuPositiveRank LiLiuRemoteReflection ConditionalGoldbach Complex Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- The diagonal, continued model and spectral-threshold contribution on the chosen strip points. -/
def gridDeduction (N : ℕ) [NeZero N] {r : ℕ} (s : Fin r ↪ Point N) (t : ℝ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  (∑ i, ∑ j, z i*conj (z j)*(diagonalSeries N ((s i).1+conj (s j).1) +
    continuedModel N (s i).1 (conj (s j).1) +
    (t:ℂ)*((1+(s i).1)*(1+conj (s j).1))*evaluationGram N (s i).1 (s j).1)).re

private theorem column_synthesis {N r : ℕ} [NeZero N] (f : Fin r → Character N → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) :
    (↑(‖∑ j, z j • oddSample (f j)‖^2 : ℝ):ℂ) =
      ∑ i, ∑ j, (z i*conj (z j))*((2/(N.totient:ℂ))*
        ∑ χ ∈ oddCharacters N, f i χ*conj (f j χ)) := by
  classical
  have hlin : (∑ j, z j • oddSample (f j)) = oddSample (fun χ => ∑ j, z j*f j χ) := by
    ext χ
    change (∑ j, z j • oddSample (f j)).ofLp χ = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ j, z j*((Real.sqrt (2/(N.totient:ℝ)):ℂ)*f j χ.val)) =
      (Real.sqrt (2/(N.totient:ℝ)):ℂ)*(∑ j, z j*f j χ.val)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hs (χ : Character N) : ((‖∑ j, z j*f j χ‖^2:ℝ):ℂ) =
      ∑ i, ∑ j, (z i*conj (z j))*(f i χ*conj (f j χ)) := by
    rw [Complex.sq_norm,← Complex.mul_conj,map_sum]
    simp only [map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hlin,oddSample_norm_sq,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_natCast]
  simp only [hs,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The normalized true character Gram form minus its exact deductions equals the
signed frozen Hardy form after clearing the two strip weights. -/
theorem signed_form_eq {N r : ℕ} [NeZero N] (hN : 4 ≤ N) (s : Fin r ↪ Point N) (t : ℝ)
    (z : EuclideanSpace ℂ (Fin r)) :
    ‖∑ j, z j • oddSample (fun χ : Character N => logDerivative χ (s j).1)‖^2 -
        gridDeduction N s t z =
      (∑ i, ∑ j, z i*conj (z j)*((1+(s i).1)*(1+conj (s j).1))*
        (frozenHardyKernel N (s i).1 (s j).1 - (t:ℂ)*evaluationGram N (s i).1 (s j).1)).re := by
  let f (i : Fin r) (χ : Character N) := logDerivative χ (s i).1
  have hNr : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hp (j : Fin r) : 0 < (s j).1.re :=
    (one_div_pos.mpr (Real.log_pos hNr)).trans (s j).2.1
  have hplus (j : Fin r) : 1+(s j).1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [add_re,one_re,zero_re] at h
    linarith only [h,hp j]
  have hconj (j : Fin r) : 1+conj (s j).1 ≠ 0 := by
    simpa only [map_add,map_one] using (map_ne_zero (starRingEnd ℂ)).mpr (hplus j)
  have hmain := congrArg Complex.re (column_synthesis f z)
  change ‖∑ j, z j • oddSample (f j)‖^2 = _ at hmain
  rw [hmain,gridDeduction, ← Complex.sub_re]
  apply congrArg Complex.re
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← LiLiuHardyBridge.kernel_agrees]
  simp only [weightedKernel, ConditionalGoldbach.residual, characterKernel,conj_conj,f]
  field_simp [hplus i,hconj j]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.signed_form_eq

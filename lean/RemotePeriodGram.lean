import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory AddCircle Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemotePeriod

/-- Orthogonality on any full period, with an arbitrary finite set of distinct integer frequencies. -/
theorem integral_period_gram {ι : Type*} (S : Finset ι) (freq : ι → ℤ)
    (hf : Function.Injective freq) (x : ι → ℂ) (a h : ℝ) (hh : 0 < h) :
    (∫ t in a..a+h, ‖∑ j ∈ S, x j *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * freq j * t / h)‖^2) =
      h * ∑ j ∈ S, ‖x j‖^2 := by
  classical
  let _ : Fact (0 < h) := ⟨hh⟩
  let F : C(AddCircle h, ℂ) := ∑ j ∈ S, x j • fourier (-(freq j))
  have orth := (@orthonormal_fourier h _).comp (fun j => -(freq j)) (neg_injective.comp hf)
  have gram := orth.inner_sum x x S
  have hs : ContinuousMap.toLp 2 haarAddCircle ℂ F =
      ∑ j ∈ S, x j • (@fourierLp h _ 2 _ (-(freq j))) := by
    simp [F, map_sum, map_smul, fourierLp]
  change inner ℂ (∑ j ∈ S, x j • @fourierLp h _ 2 _ (-(freq j)))
      (∑ j ∈ S, x j • @fourierLp h _ 2 _ (-(freq j))) = _ at gram
  rw [← hs, ContinuousMap.inner_toLp] at gram
  have normsq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = conj z * z := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have normGram : (∫ t : AddCircle h, ‖F t‖^2 ∂haarAddCircle) = ∑ j ∈ S, ‖x j‖^2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_sum]
    simpa only [normsq, mul_comm] using gram
  rw [integral_haarAddCircle, smul_eq_mul] at normGram
  have Fval (t : ℝ) : F (t : AddCircle h) =
      ∑ j ∈ S, x j * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * freq j * t / h) := by
    simp only [F, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      fourier_coe_apply, Int.cast_neg]
    apply sum_congr rfl
    intro j _
    congr 2
    ring
  simp_rw [← Fval]
  rw [AddCircle.intervalIntegral_preimage h a (fun z => ‖F z‖^2)]
  calc
    _ = h * (h⁻¹ * ∫ t : AddCircle h, ‖F t‖^2) := by
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    _ = _ := by rw [normGram]

/-- The full period starting at one for the frequencies indexed by `Fin k`. -/
theorem integral_one_period_gram {k : ℕ} (x : Fin k → ℂ) (h : ℝ) (hh : 0 < h) :
    (∫ t in (1 : ℝ)..1+h, ‖∑ j : Fin k, x j *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) * t / h)‖^2) =
      h * ∑ j : Fin k, ‖x j‖^2 := by
  simpa using integral_period_gram univ (fun j : Fin k => (j.val : ℤ))
    (by
      intro i j hij
      change (i.val : ℤ) = (j.val : ℤ) at hij
      exact Fin.ext (by exact_mod_cast hij)) x 1 h hh

end LiLiuRemotePeriod

#print axioms LiLiuRemotePeriod.integral_period_gram
#print axioms LiLiuRemotePeriod.integral_one_period_gram

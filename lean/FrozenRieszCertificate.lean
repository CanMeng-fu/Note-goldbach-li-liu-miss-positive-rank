import FrozenReduction
import RemoteRieszFinitePoints
import RemoteRieszBudget
import RemoteRieszEntryError

noncomputable section
open Filter LiLiuPositiveRank LiLiuFrozenReduction LiLiuKernelIndex
open scoped Topology ComplexConjugate

namespace LiLiuRemoteRiesz

def shiftedEntries {N m : ℕ} (s : Fin m ↪ Point N) (t : ℝ) (K : ℂ → ℂ → ℂ)
    (i j : Fin m) := K (s i) (s j) - (t:ℂ)*evaluationGram N (s i) (s j)

/-- A single finite prime-power cutoff, with a rigorous error budget valid
for every unit combination of the k tests. -/
def PolynomialCertificate (N k : ℕ) [NeZero N] (t : ℝ) : Prop :=
  ∃ (m : ℕ) (s : Fin m ↪ Point N) (w : Fin k → Fin m → ℂ) (n : ℕ), 2 ≤ n ∧
    ∀ x : Fin k → ℂ, ‖x‖ = 1 →
      formBudget w (fun i j => entryRadius N n (s i) (s j)) <
        kernelQuadratic (shiftedEntries s t (approximateHardyKernel N n)) w x

private theorem frozen_coords {N k : ℕ} [NeZero N] (t : ℝ) :
    FinitePositiveCertificate N k t ↔
      ∃ (m : ℕ) (s : Fin m ↪ Point N) (w : Fin k → Fin m → ℂ), ∀ x : Fin k → ℂ, ‖x‖ = 1 →
        0 < kernelQuadratic (shiftedEntries s t (frozenHardyKernel N)) w x := by
  simpa only [kernelQuadratic, combinedCoefficients, shiftedEntries, ← mul_assoc,
    starRingEnd_apply] using (finitePositiveCertificate_iff_points (N:=N) (k:=k) t)

theorem polynomialCertificate_iff {N k : ℕ} [NeZero N] (hN : 4 ≤ N)
    (hg : frozenLocalGRH N) (t : ℝ) :
    FinitePositiveCertificate N k t ↔ PolynomialCertificate N k t := by
  rw [frozen_coords]
  constructor
  · rintro ⟨m, s, w, hw⟩
    have hlim (i j : Fin m) := (approximateHardyKernel_tendsto hN hg (s i).2 (s j).2).sub_const
      ((t:ℂ)*evaluationGram N (s i) (s j))
    obtain ⟨η, hη, hpos⟩ := finite_kernel_stability _ (fun n : ℕ =>
      shiftedEntries s t (approximateHardyKernel N n)) w hw hlim
    have hsmall := (formBudget_tendsto_zero w (fun i j =>
      entryRadius_tendsto_zero hN (s i).2 (s j).2)).eventually_lt_const hη
    have h : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ x : Fin k → ℂ, ‖x‖ = 1 →
        formBudget w (fun i j => entryRadius N n (s i) (s j)) <
        kernelQuadratic (shiftedEntries s t (approximateHardyKernel N n)) w x := by
      filter_upwards [eventually_ge_atTop (2:ℕ), hpos, hsmall] with n hn hp he
      exact ⟨hn, fun x hx => he.trans (hp x hx)⟩
    obtain ⟨n, hn⟩ := h.exists
    exact ⟨m, s, w, n, hn⟩
  · rintro ⟨m, s, w, n, hn, hw⟩
    refine ⟨m, s, w, fun x hx => ?_⟩
    have herr (i j : Fin m) :
        ‖shiftedEntries s t (approximateHardyKernel N n) i j -
          shiftedEntries s t (frozenHardyKernel N) i j‖ ≤ entryRadius N n (s i) (s j) := by
      unfold shiftedEntries
      rw [show ∀ a b d : ℂ, (a-d)-(b-d) = a-b from fun _ _ _ => by ring]
      exact approximateHardyKernel_error_le hN hg (by exact_mod_cast hn : 2 ≤ (n:ℝ)) (s i).2 (s j).2
    have h := (abs_le.mp (abs_kernelQuadratic_sub_le herr w x hx)).2
    linarith only [hw x hx, h]

def UniformPolynomialCertificates : Prop :=
  ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N:ℝ) →
    frozenLocalGRH N →
    trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N /
      (32*((max 1 ⌊(Real.log N)^2⌋₊ : ℕ):ℝ)) →
    PolynomialCertificate N (max 1 ⌊(Real.log N)^2⌋₊) (cutoff N)

/-- At the exact original threshold and full requested count, a finite prime
polynomial with an explicit error margin is both necessary and sufficient. -/
theorem original_iff_polynomial_certificates : Goal ↔ UniformPolynomialCertificates := by
  rw [original_iff_certificates]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, fun N _ hn he hl hg hm => ?_⟩
    exact (polynomialCertificate_iff (ConditionalGoldbach.large_parameters hl).1 hg _).mp
      (h N hn he hl hg hm)
  · rintro ⟨n, h⟩
    refine ⟨n, fun N _ hn he hl hg hm => ?_⟩
    exact (polynomialCertificate_iff (ConditionalGoldbach.large_parameters hl).1 hg _).mpr
      (h N hn he hl hg hm)

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.polynomialCertificate_iff
#print axioms LiLiuRemoteRiesz.original_iff_polynomial_certificates

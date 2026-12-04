import FrozenPolynomialTail
import RemoteGridNonpositive

noncomputable section
open Filter Finset LiLiuPositiveRank LiLiuFrozenReduction LiLiuKernelIndex
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Failure of the true positive-index certificate forces one common subspace
of persistent, strictly negative tail corrections over the entire prefix range. -/
theorem eventually_frozen_tail_obstruction {c : ℝ} (hc : 1<c) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      let k := max 1 ⌊L^2⌋₊
      let r := 2*k
      ¬FinitePositiveCertificate N k (cutoff N) →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)), k/2+1 ≤ Module.finrank ℂ W ∧
        ∀ z ∈ W, ∀ D : ℝ, 1≤D → D≤1+h →
          selbergTailCorrection (N:=N) c D z ≤ -(modelGain c/2)*L^2*‖z‖^2 := by
  obtain ⟨h,hh,hpos⟩ := eventually_finite_selberg_margin hc
  refine ⟨h,hh,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hpos,eventually_ge_atTop (4:ℕ),hl.eventually_gt_atTop (8*c)] with N hp hn hL
  intro inst he L k r hfail
  obtain ⟨U,hdU,hU⟩ := hp inst he
  let s := regularEmbedding r hc hL
  let A : Matrix (Fin r) (Fin r) ℂ := fun i j =>
    ((1+(s i).val)*(1+conj (s j).val)) *
      (frozenHardyKernel N (s i).val (s j).val-(cutoff N:ℂ)*evaluationGram N (s i).val (s j).val)
  have heq (z : EuclideanSpace ℂ (Fin r)) :
      (∑ i,∑ j,z i*conj (z j)*A i j).re = exactSignedForm s (cutoff N) z := by
    unfold exactSignedForm
    apply congrArg Complex.re
    apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [A]
    ring
  rcases grid_inertia_dichotomy A k with ⟨V,hV,hv⟩|⟨V,hV,hv⟩
  · exfalso
    apply hfail
    apply certificate_of_kernel_subspace s V hV (cutoff N)
    intro z hz hz0
    change 0<exactSignedForm s (cutoff N) z
    exact (hv z hz hz0).trans_eq (heq z)
  · refine ⟨U ⊓ V,?_,?_⟩
    · have hi := finrank_intersect_loss U V
      dsimp only [r,k,L] at *
      omega
    · intro z hz D hD hDh
      have htrue := hv z hz.2
      rw [heq] at htrue
      change exactSignedForm (regularEmbedding r hc hL) (cutoff N) z ≤ 0 at htrue
      rw [frozen_form_eq_finite_add_tail hn hc hL D z] at htrue
      have hf := hU z hz.1 D hD hDh
      dsimp only [L]
      linarith only [hf,htrue]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_frozen_tail_obstruction

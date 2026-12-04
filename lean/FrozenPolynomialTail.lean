import PolynomialPrimeModelRank

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction LiLiuKernelIndex
open LiLiuRemoteReflection
open ConditionalGoldbach (Character logDerivative continuedModel)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- The exact change of the prime Gram minus the corresponding change in
diagonal. Both the original continued model and the Hardy cost cancel. -/
def selbergTailCorrection {N r : ℕ} [NeZero N] (c D : ℝ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let s := fun j : Fin r => gridPoint c L j
  ‖∑ j,z j • oddSample (fun χ : Character N => logDerivative χ (s j))‖^2 -
    ‖∑ j,z j • oddSample (longSample N D (s j))‖^2 -
    (analyticDiagonal N s z-finiteDiagonal N (Real.exp (D*L)) s z)

theorem frozen_form_eq_finite_add_tail {N r : ℕ} [NeZero N] (hn : 4≤N) {c : ℝ}
    (hc : 1<c) (hL : 8*c<Real.log N) (D : ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    exactSignedForm (regularEmbedding r hc hL) (cutoff N) z =
      finiteSelbergMargin (N:=N) c D z + selbergTailCorrection (N:=N) c D z := by
  let s := regularEmbedding r hc hL
  have h := signed_form_eq hn s (cutoff N) z
  change _ = exactSignedForm s (cutoff N) z at h
  change exactSignedForm s (cutoff N) z = _
  rw [←h,grid_eq_analytic_add_model]
  let p := fun j : Fin r => gridPoint c (Real.log N) j
  have heq : -modelHardyDeduction N s (cutoff N) z =
      (∑ i,∑ j,z i*conj (z j)*(-continuedModel N (p i) (conj (p j)))).re -
      (∑ i,∑ j,z i*conj (z j)*hardyGridMatrix N c r i j).re := by
    unfold modelHardyDeduction
    rw [←Complex.neg_re,←Complex.sub_re]
    apply congrArg Complex.re
    simp only [←sum_sub_distrib,←sum_neg_distrib]
    apply sum_congr rfl fun i _ => ?_
    apply sum_congr rfl fun j _ => ?_
    dsimp only [s,p,regularEmbedding_val,hardyGridMatrix,hardyLineMatrix,gridPoint]
    ring
  dsimp only [finiteSelbergMargin,selbergTailCorrection]
  dsimp only [s,p,regularEmbedding_val] at heq ⊢
  linarith only [heq]

/-- A pointwise failure of the frozen certificate requires corrections at
least this negative on every subspace of codimension at most floor(k/2):
the contrapositive uses only the exact margin identity above. -/
theorem eventually_polynomial_tail_test {c : ℝ} (hc : 1<c) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      let k := max 1 ⌊L^2⌋₊
      let r := 2*k
      ∀ D : ℝ, 1≤D → D≤1+h →
      ∀ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V) ≤ k/2 →
        (∀ z ∈ V, z≠0 →
          -(modelGain c/2)*L^2*‖z‖^2 < selbergTailCorrection (N:=N) c D z) →
        FinitePositiveCertificate N k (cutoff N) := by
  obtain ⟨h,hh,hpos⟩ := eventually_finite_selberg_margin hc
  refine ⟨h,hh,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hpos,eventually_ge_atTop (4:ℕ),hl.eventually_gt_atTop (8*c)] with N hp hn hL
  intro inst he L k r D hD hDh V hV htail
  obtain ⟨U,hdU,hU⟩ := hp inst he
  have hinter := finrank_intersect_loss U V
  have hdim : k≤Module.finrank ℂ (U ⊓ V : Submodule ℂ (EuclideanSpace ℂ (Fin r))) := by
    dsimp only [r,k,L] at *
    omega
  apply certificate_of_kernel_subspace (regularEmbedding r hc hL) (U ⊓ V) hdim (cutoff N)
  intro z hz hz0
  change 0<exactSignedForm (regularEmbedding r hc hL) (cutoff N) z
  rw [frozen_form_eq_finite_add_tail hn hc hL D z]
  have hf := hU z hz.1 D hD hDh
  have ht := htail z hz.2 hz0
  dsimp only [L] at ht
  linarith only [hf,ht]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.frozen_form_eq_finite_add_tail
#print axioms LiLiuRemoteSelberg.eventually_polynomial_tail_test

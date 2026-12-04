import PhysicalCompressionMatrix
import EntrySpectralBound
import ReciprocalTraceMatrix
import PositiveTraceFilter
import BalancedTraceCertificate

noncomputable section

open Matrix Finset MeasureTheory
open ConditionalGoldbach GoldbachSpectral435 LiLiuPositiveRank LiLiuDilationBridge

namespace LiLiuTraceFilter

/-- The witness uses matrix entries, natural powers, a linear solve, and a strict trace bound. -/
def TraceWitness {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  let H := 1 + ∑ i, ∑ j, |B i j|
  ∃ (m : ℕ) (C : Matrix (Fin n) (Fin n) ℝ),
    let W := (1 - H⁻¹ • B)^m
    (1+W)^2 * C = 1-W ∧ (k : ℝ)-1 < C.trace

theorem traceWitness_iff {n k : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    TraceWitness B k ↔ k ≤ (univ.filter (fun i => 0 < hB.eigenvalues i)).card := by
  let H := 1 + ∑ i, ∑ j, |B i j|
  obtain ⟨hp,hb⟩ := eigenvalues_le_entry_sum_budget hB
  rw [count_iff_exists_score hB.eigenvalues (H := H) hp hb]
  constructor
  · rintro ⟨m,C,hC,h⟩
    exact ⟨m, (reciprocal_trace_matrix hB hp hb m).2 C hC ▸ h⟩
  · rintro ⟨m,h⟩
    obtain ⟨C,hC,_⟩ := (reciprocal_trace_matrix hB hp hb m).1
    exact ⟨m,C,hC, ((reciprocal_trace_matrix hB hp hb m).2 C hC).symm ▸ h⟩

theorem traceWitness_of_balanced {n k : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (cert : BalancedWitness B k) : TraceWitness B k :=
  (traceWitness_iff hB).2 (count_of_balanced_witness hB cert)

/-- This uses the arithmetic residual at the exact platform threshold on a finite family
of arbitrary dimension and support. The matrix and its normalization are determined by entries. -/
def UniformTraceWitness : Prop :=
  ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
    frozenLocalGRH N →
    let k := max 1 ⌊(Real.log N)^2⌋₊
    trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2) * LiLiuPositiveRank.singularSeries N / (32*(k : ℝ)) →
    ∃ (n d : ℕ) (_ : 0 < d) (F : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ))
      (_ : ∀ x, FiniteModelWeight (F x)), TraceWitness (residueMatrix N d (LiLiuFrozenReduction.cutoff N) F) k

theorem frozen_iff_uniform_trace : LiLiuFrozenReduction.Goal ↔ UniformTraceWitness := by
  rw [frozen_iff_uniform_residue_excess]
  constructor
  · rintro ⟨N₀,h⟩
    refine ⟨N₀,?_⟩
    intro N instN hn he hl hg k hm
    obtain ⟨d,hd,F,W,pos⟩ := h N hn he hl hg hm
    obtain ⟨hB,spec⟩ := residueMatrix_spec hd he hl hg F W (LiLiuFrozenReduction.cutoff N)
    refine ⟨k,d,hd,F,W,traceWitness_iff hB |>.2 ?_⟩
    have allpos (i : Fin k) : 0 < hB.eigenvalues i := by
      let v := hB.eigenvectorBasis i
      have hv : ∑ j, v j ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq]
        simp [v]
      have unitdot : dotProduct (⇑v) (⇑v) = 1 := by simpa [dotProduct, sq] using hv
      have p := pos (⇑v) hv
      rw [← spec, hB.mulVec_eigenvectorBasis i, dotProduct_smul, unitdot, smul_eq_mul,
        mul_one] at p
      exact p
    rw [Finset.filter_true_of_mem (fun i _ => allpos i), card_univ, Fintype.card_fin]
  · rintro ⟨N₀,h⟩
    refine ⟨N₀,?_⟩
    intro N instN hn he hl hg k hm
    obtain ⟨n,d,hd,F,W,cert⟩ := h N hn he hl hg hm
    obtain ⟨hB,spec⟩ := residueMatrix_spec hd he hl hg F W (LiLiuFrozenReduction.cutoff N)
    obtain ⟨L,_,hpos⟩ := positive_tests_of_eigenvalue_count hB ((traceWitness_iff hB).mp cert)
    refine ⟨d,hd,F.comp L, fun x => W (L x), ?_⟩
    intro x hx
    have hne : x ≠ 0 := by rintro rfl; simp at hx
    exact spec (L x) ▸ hpos x hne

end LiLiuTraceFilter

#print axioms LiLiuTraceFilter.traceWitness_iff
#print axioms LiLiuTraceFilter.traceWitness_of_balanced
#print axioms LiLiuTraceFilter.frozen_iff_uniform_trace

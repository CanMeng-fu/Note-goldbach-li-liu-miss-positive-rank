import RemoteSingularCount
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open Finset LiLiuRemoteSingular

namespace LiLiuRemoteSelberg

/-- Only the finite-dimensional span of the columns is needed in the codomain. -/
private theorem column_trace_subspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} (f : Fin r → H) {τ : ℝ} (hτ : 0 < τ) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)*τ ≤ ∑ j, ‖f j‖^2 ∧
      ∀ z ∈ W, ‖∑ j, z j • f j‖^2 ≤ τ*‖z‖^2 := by
  classical
  let V := Submodule.span ℂ (Set.range f)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  let g (j : Fin r) : V := ⟨f j, Submodule.subset_span ⟨j,rfl⟩⟩
  let b := stdOrthonormalBasis ℂ V
  let A : Matrix (Fin (Module.finrank ℂ V)) (Fin r) ℂ := fun a j => b.repr (g j) a
  refine ⟨smallSubspace A (Real.sqrt τ), ?_, ?_⟩
  · rw [smallSubspace_codim, ← Real.sq_sqrt hτ.le]
    nth_rw 1 [Real.sqrt_sq (Real.sqrt_nonneg _)]
    apply (largeDirections_mass_le A _).trans_eq
    apply sum_congr rfl
    intro j _
    change (∑ a, ‖b.repr (g j) a‖^2) = _
    rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
    rfl
  · intro z hz
    have hmap : A.toEuclideanLin z = b.repr (∑ j, z j • g j) := by
      rw [map_sum]
      simp only [map_smul]
      apply PiLp.ext
      intro a
      change (∑ j, b.repr (g j) a * z j) = (∑ j, z j • b.repr (g j)).ofLp a
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have hnorm : ‖A.toEuclideanLin z‖ = ‖∑ j, z j • f j‖ := by
      rw [hmap, b.repr.norm_map]
      change ‖V.subtype (∑ j, z j • g j)‖ = _
      simp only [map_sum, map_smul]
      rfl
    have h := pow_le_pow_left₀ (norm_nonneg _) (smallSubspace_norm_le A (Real.sqrt_nonneg τ) hz) 2
    simpa only [hnorm, mul_pow, Real.sq_sqrt hτ.le] using h

/-- An absolutely summable tail of weighted rows can be removed with its exact
trace budget. The estimate holds for the entire infinite sum on one subspace. -/
theorem trace_tail_subspace {r : ℕ} (w : ℕ → ℝ) (v : ℕ → Fin r → ℂ)
    (hw : ∀ a, 0 ≤ w a) (hs : Summable w) (hv : ∀ a j, ‖v a j‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)*τ ≤ (r:ℝ)*∑' a, w a ∧
      ∀ z ∈ W, (∑' a, w a * ‖∑ j, z j*v a j‖^2) ≤ τ*‖z‖^2 := by
  let row := fun (j : Fin r) (a : ℕ) => (Real.sqrt (w a):ℂ)*v a j
  have hsq (a : ℕ) (x : ℂ) : ‖(Real.sqrt (w a):ℂ)*x‖^2 = w a * ‖x‖^2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw a)]
  have hbound (j : Fin r) (a : ℕ) : ‖row j a‖^2 ≤ w a := by
    change ‖(Real.sqrt (w a):ℂ)*v a j‖^2 ≤ w a
    rw [hsq]
    exact mul_le_of_le_one_right (hw _) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hv a j) 2)
  have hsum (j : Fin r) : Summable (fun a => ‖row j a‖^2) :=
    hs.of_nonneg_of_le (fun a => sq_nonneg _) (hbound j)
  let f (j : Fin r) : lp (fun _ : ℕ => ℂ) 2 :=
    ⟨row j, memℓp_gen (by simpa using hsum j)⟩
  have hlen (u : lp (fun _ : ℕ => ℂ) 2) : ‖u‖^2 = ∑' a, ‖u a‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) u
  have hcol (j : Fin r) : ‖f j‖^2 ≤ ∑' a, w a := by
    rw [hlen]
    exact (hsum j).tsum_le_tsum (hbound j) hs
  obtain ⟨W,hW,hform⟩ := column_trace_subspace f hτ
  refine ⟨W, hW.trans ?_, ?_⟩
  · simpa using (sum_le_sum (s:=univ) (fun j _ => hcol j))
  · intro z hz
    have h := hform z hz
    rw [hlen] at h
    apply le_trans (le_of_eq (tsum_congr fun a => ?_)) h
    rw [lp.coeFn_sum, Finset.sum_apply]
    have heq : (∑ j, (z j • f j) a) = (Real.sqrt (w a):ℂ)*(∑ j, z j*v a j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      change z j * ((Real.sqrt (w a):ℂ)*v a j) = _
      ring
    rw [heq, hsq]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.trace_tail_subspace

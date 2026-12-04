import RemoteSingularCount

noncomputable section
open Finset Complex LiLiuRemoteSingular
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem weighted_rows {α : Type*} [Fintype α] {r : ℕ}
    (w : α → ℝ) (v : α → Fin r → ℂ) (hw : ∀ a, 0 ≤ w a) (hv : ∀ a j, ‖v a j‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ)*η ≤ (r:ℝ)*∑ a, w a ∧
      ∀ z ∈ V, (∑ a, w a * ‖∑ j, z j * v a j‖^2) ≤ η*‖z‖^2 := by
  let A : Matrix α (Fin r) ℂ := fun a j => (Real.sqrt (w a):ℂ)*v a j
  have hn (a : α) : ‖(Real.sqrt (w a):ℂ)‖ = Real.sqrt (w a) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨smallSubspace A (Real.sqrt η), ?_, ?_⟩
  · rw [smallSubspace_codim, ← Real.sq_sqrt hη.le]
    nth_rw 1 [Real.sqrt_sq (Real.sqrt_nonneg _)]
    apply (largeDirections_mass_le A (Real.sqrt η)).trans
    calc
      _ ≤ ∑ _j : Fin r, ∑ a, w a := by
        apply sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
        change ‖(Real.sqrt (w a):ℂ)*v a j‖^2 ≤ w a
        rw [norm_mul, mul_pow, hn, Real.sq_sqrt (hw a)]
        exact mul_le_of_le_one_right (hw a)
          (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hv a j) 2)
      _ = _ := by simp
  · intro z hz
    have he (a : α) : A.toEuclideanLin z a = (Real.sqrt (w a):ℂ)*(∑ j, z j*v a j) := by
      change (∑ j, ((Real.sqrt (w a):ℂ)*v a j)*z j) = _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have hs := pow_le_pow_left₀ (norm_nonneg _) (smallSubspace_norm_le A (Real.sqrt_nonneg η) hz) 2
    simpa only [EuclideanSpace.norm_sq_eq (A.toEuclideanLin z), he, norm_mul, mul_pow,
      hn, Real.sq_sqrt (hw _), Real.sq_sqrt hη.le] using hs

/-- The pairing of two weighted row families is small away from at most their
combined squared singular value mass divided by the threshold. -/
theorem low_pair_subspace {α : Type*} [Fintype α] {r : ℕ} (w : α → ℝ)
    (v u : α → Fin r → ℂ) (d : α → ℂ) (hw : ∀ a, 0 ≤ w a)
    (hv : ∀ a j, ‖v a j‖ ≤ 1) (hu : ∀ a j, ‖u a j‖ ≤ 1) (hd : ∀ a, ‖d a‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)*η ≤ 2*(r:ℝ)*∑ a, w a ∧
      ∀ z ∈ W, ‖∑ a, d a*(w a:ℂ)*(∑ j, z j*v a j)*conj (∑ j, z j*u a j)‖ ≤ η*‖z‖^2 := by
  obtain ⟨V, hVdim, hV⟩ := weighted_rows w v hw hv hη
  obtain ⟨U, hUdim, hU⟩ := weighted_rows w u hw hu hη
  refine ⟨V ⊓ U, ?_, ?_⟩
  · have hdim : Module.finrank ℂ (_ ⧸ V ⊓ U) ≤
        Module.finrank ℂ (_ ⧸ V) + Module.finrank ℂ (_ ⧸ U) := by
      have h₁ := V.finrank_quotient_add_finrank
      have h₂ := U.finrank_quotient_add_finrank
      have h₃ := (V ⊓ U).finrank_quotient_add_finrank
      have h₄ := V.finrank_sup_add_finrank_inf_eq U
      have h₅ := (V ⊔ U).finrank_le
      omega
    have hreal : (Module.finrank ℂ (_ ⧸ V ⊓ U):ℝ) ≤
        (Module.finrank ℂ (_ ⧸ V):ℝ) + (Module.finrank ℂ (_ ⧸ U):ℝ) := by exact_mod_cast hdim
    linarith only [mul_le_mul_of_nonneg_right hreal hη.le, hVdim, hUdim]
  · intro z hz
    let f := fun a => ∑ j, z j*v a j
    let g := fun a => ∑ j, z j*u a j
    have hh (a : α) :
        ‖d a*(w a:ℂ)*f a*conj (g a)‖ ≤ (w a*‖f a‖^2 + w a*‖g a‖^2)/2 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _), Complex.norm_conj]
      have h₁ := mul_le_mul_of_nonneg_right (hd a)
        (mul_nonneg (mul_nonneg (hw a) (norm_nonneg (f a))) (norm_nonneg (g a)))
      have h₂ := mul_nonneg (hw a) (sq_nonneg (‖f a‖-‖g a‖))
      nlinarith only [h₁,h₂]
    have hVG : ∑ a, w a*‖f a‖^2 ≤ η*‖z‖^2 := hV z hz.1
    have hUG : ∑ a, w a*‖g a‖^2 ≤ η*‖z‖^2 := hU z hz.2
    apply (norm_sum_le _ _).trans ((sum_le_sum fun a _ => hh a).trans ?_)
    rw [← sum_div, sum_add_distrib]
    linarith

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_pair_subspace

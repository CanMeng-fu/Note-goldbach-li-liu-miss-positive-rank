import RemoteModelEulerGram
import RemoteSingularCount

noncomputable section
open Complex Matrix Finset LiLiuRemoteSingular
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace LiLiuRemoteSelberg

def finiteDefect {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (s : Fin r → ℂ) (Y : ℕ) :
    Matrix (Fin r) (Fin r) ℂ := fun i j =>
  B i j * ∑ n ∈ Finset.Icc 1 Y, (n:ℂ)^(-1+s i+conj (s j))

theorem finiteDefect_posSemidef {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (hB : B.PosSemidef)
    (s : Fin r → ℂ) (Y : ℕ) : (finiteDefect B s Y).PosSemidef := by
  let F (n : ℕ) : Matrix (Fin r) (Fin r) ℂ := fun i j => (n:ℂ)^(-1+s i+conj (s j))
  have hr (n : ℕ) (hn : n ∈ Finset.Icc 1 Y) : (F n).PosSemidef := by
    have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    let v := fun i => (n:ℂ)^(-(1/2)+s i)
    have hc (j : Fin r) : conj (v j) = (n:ℂ)^(-(1/2)+conj (s j)) := by
      simp only [v, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_conj, map_mul,
        ← Complex.natCast_log, conj_ofReal, map_add, map_neg, map_div₀, map_one, map_ofNat]
    have he : F n = vecMulVec v (star v) := by
      ext i j
      simp only [F, vecMulVec_apply, Pi.star_apply, Complex.star_def, hc, v,
        ← Complex.cpow_add _ _ hn0]
      congr 1
      ring
    rw [he]
    exact posSemidef_vecMulVec_self_star v
  have hsum : (∑ n ∈ Finset.Icc 1 Y, F n).PosSemidef := by
    exact (Finset.sum_nonneg fun n hn => (hr n hn).nonneg).posSemidef
  have he : finiteDefect B s Y = B.hadamard (∑ n ∈ Finset.Icc 1 Y, F n) := by
    ext i j
    change B i j * _ = B i j * (∑ n ∈ Finset.Icc 1 Y, F n) i j
    rw [Matrix.sum_apply]
  exact he ▸ hB.hadamard hsum

theorem finiteDefect_trace {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (s : Fin r → ℂ) (Y : ℕ)
    {b σ : ℝ} (hb : ∀ i, B i i = (b:ℂ)) (hσ : ∀ i, (s i).re = σ) :
    (finiteDefect B s Y).trace.re = (r:ℝ)*b*∑ n ∈ Finset.Icc 1 Y, (n:ℝ)^(-1+2*σ) := by
  have he (i : Fin r) : (-1+s i+conj (s i):ℂ) = ((-1+2*σ:ℝ):ℂ) := by
    apply Complex.ext <;> simp [hσ, two_mul, add_assoc]
  have hdiag (i : Fin r) : ((finiteDefect B s Y) i i).re =
      b*∑ n ∈ Finset.Icc 1 Y, (n:ℝ)^(-1+2*σ) := by
    simp only [finiteDefect, hb, he]
    simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

/-- Positive semidefinite trace truncation for the z_i conjugate(z_j) convention. -/
theorem psd_trace_subspace {r : ℕ} (F : Matrix (Fin r) (Fin r) ℂ) (hF : F.PosSemidef)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)*τ ≤ F.trace.re ∧
      ∀ z ∈ W, (∑ i, ∑ j, z i*conj (z j)*F i j).re ≤ τ*‖z‖^2 := by
  let A := CFC.sqrt Fᵀ
  have hpos : A.PosSemidef := (CFC.sqrt_nonneg Fᵀ).posSemidef
  have hA : Aᴴ*A = Fᵀ := by
    rw [hpos.isHermitian.eq]
    exact (sq A) ▸ CFC.sq_sqrt Fᵀ hF.transpose.nonneg
  refine ⟨smallSubspace A (Real.sqrt τ), ?_, ?_⟩
  · rw [smallSubspace_codim, ← Real.sq_sqrt hτ.le]
    nth_rw 1 [Real.sqrt_sq (Real.sqrt_nonneg _)]
    apply (largeDirections_mass_le A _).trans_eq
    rw [← F.trace_transpose, ← hA, Matrix.trace, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · intro z hz
    have hinner : inner ℂ (A.toEuclideanLin z) (A.toEuclideanLin z) =
        inner ℂ z (Fᵀ.toEuclideanLin z) := by
      rw [← hA]
      change _ = inner ℂ z (toLpLin 2 2 (Aᴴ*A) z)
      rw [toLpLin_mul_same]
      change _ = inner ℂ z (Aᴴ.toEuclideanLin (A.toEuclideanLin z))
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have he : (∑ i, ∑ j, z i*conj (z j)*F i j).re = ‖A.toEuclideanLin z‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜:=ℂ), hinner, EuclideanSpace.inner_eq_star_dotProduct]
      rw [dotProduct_comm]
      change _ = (dotProduct (star z.ofLp) (Fᵀ *ᵥ z.ofLp)).re
      rw [dot_mulVec_eq_sum_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [Pi.star_apply, Complex.star_def, transpose_apply]
      ring
    rw [he]
    simpa only [mul_pow, Real.sq_sqrt hτ.le] using
      pow_le_pow_left₀ (norm_nonneg _) (smallSubspace_norm_le A (Real.sqrt_nonneg τ) hz) 2

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.finiteDefect_posSemidef
#print axioms LiLiuRemoteSelberg.finiteDefect_trace
#print axioms LiLiuRemoteSelberg.psd_trace_subspace

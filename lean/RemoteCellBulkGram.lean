import RemoteCellCovarianceForm
import RemoteFrobeniusSubspace

noncomputable section
open Filter Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- On almost all directions the full cell covariance is close to its actual
diagonal, for families of size up to a constant times log(N)^(2-2η).
The family can be chosen after the modulus. -/
theorem eventually_cell_bulk_gram {η ε θ : ℝ} (hη : 0<η) (hε : 0<ε) (_hθ : 0<θ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let L := Real.log N
      ∀ r : ℕ, (4114:ℝ)^2*(r:ℝ)*(L^η)^2 ≤ θ*ε^2*L^2 → ∀ idx : Fin r ↪ ℕ,
      (∀ i, 1 ≤ idx i ∧ 4*idx i≤N) → ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (_ ⧸ V):ℝ) ≤ θ*(r:ℝ) ∧ ∀ z∈V,
          |(∑ a∈range N,‖∑ i,z i*cellSign N (idx i) a‖^2)/2 -
            ∑ i,cellDiagonal N (idx i)*‖z i‖^2| ≤ ε*((N:ℝ)/L)*‖z‖^2 := by
  filter_upwards [eventually_cell_covariance_error hη,eventually_ge_atTop (4:ℕ)] with N h hn
  intro he L r hsize idx hidx
  let τ := ε*((N:ℝ)/L)
  let B := 4114*(N:ℝ)*L^η/L^2
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ : 0<τ := by dsimp only [τ]; positivity
  let A : Matrix (Fin r) (Fin r) ℂ := fun i j => cellCovariance N (idx i) (idx j) -
    (if i=j then (cellDiagonal N (idx i):ℂ) else 0)
  have hh (i j : Fin r) : ‖A i j‖≤B := by
    have hbound : idx i+idx j+1≤N := by have := (hidx i).2; have := (hidx j).2; omega
    simpa only [A,EmbeddingLike.apply_eq_iff_eq] using h he (idx i) (idx j) (hidx i).1 hbound
  obtain ⟨V,hcod,hV⟩ := frobenius_subspace A hτ
  have hBnd : (∑ i,∑ j,‖A i j‖^2) ≤ (r:ℝ)^2*B^2 := by
    calc
      _ ≤ ∑ _i : Fin r,∑ _j : Fin r,B^2 := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hh i j) 2
      _ = _ := by simp; ring
  have hscale : (r:ℝ)*B^2 ≤ θ*τ^2 := by
    dsimp only [B,τ]
    simp only [mul_pow,div_pow]
    field_simp
    nlinarith only [hsize,mul_le_mul_of_nonneg_right hsize (sq_nonneg (N:ℝ))]
  have hc : (r:ℝ)^2*B^2≤θ*(r:ℝ)*τ^2 := by
    linarith only [mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α:=ℝ) r)]
  refine ⟨V,(mul_le_mul_iff_left₀ (sq_pos_of_pos hτ)).mp ((hcod.trans hBnd).trans hc),?_⟩
  intro z hz
  exact (cell_error_form N idx z) ▸ hV z hz

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_cell_bulk_gram

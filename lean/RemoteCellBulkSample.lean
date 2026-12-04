import RemoteCellBulkGram
import RemoteSparseOddCellEnergy

noncomputable section
open Filter Finset

namespace LiLiuRemoteSelberg

theorem indexed_cell_rows {r : ℕ} (N : ℕ) (idx : Fin r ↪ ℕ) (b : ℕ→ℂ) (a : ℕ) :
    cellIndicatorRow N (univ.image idx) b a = ∑ i,b (idx i)*cellSign N (idx i) a := by
  rw [cellIndicatorRow,sum_image (fun _ _ _ _ h => idx.injective h)]
  exact sum_congr rfl fun i _ => by simp only [cellSign,cellFlag,mul_sub,mul_ite,mul_one,mul_zero]

/-- The near-full-dimensional estimate is for the actual normalized
odd-character sample on the indicated cells. -/
theorem eventually_cell_bulk_sample {η ε θ : ℝ} (hη : 0<η) (hε : 0<ε) (hθ : 0<θ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      ∀ r : ℕ, (4114:ℝ)^2*(r:ℝ)*(L^η)^2 ≤ θ*ε^2*L^2 → ∀ idx : Fin r ↪ ℕ,
      (∀ i, 1 ≤ idx i ∧ 4*idx i≤N) → ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (_ ⧸ V):ℝ) ≤ θ*(r:ℝ) ∧ ∀ b : ℕ→ℂ,
          (WithLp.toLp 2 (fun i => b (idx i)) : EuclideanSpace ℂ (Fin r))∈V →
          |(shellPrimeNorm (N:=N) (selectedCellPrimes N (univ.image idx)) (fun p => b (p/N)))^2 -
            ∑ i,cellDiagonal N (idx i)*‖b (idx i)‖^2| ≤ ε*((N:ℝ)/L)*(∑ i,‖b (idx i)‖^2) := by
  filter_upwards [eventually_cell_bulk_gram hη hε hθ,eventually_ge_atTop (4:ℕ)] with N h hN
  intro inst he L r hr idx hi
  obtain ⟨V,hcod,hV⟩ := h he r hr idx hi
  refine ⟨V,hcod,fun b hb => ?_⟩
  let z : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun i => b (idx i))
  have hnorm : ‖z‖^2=∑ i,‖b (idx i)‖^2 := EuclideanSpace.norm_sq_eq z
  have hs := hV z hb
  rw [hnorm] at hs
  have hi' : ∀ j∈univ.image idx, 1≤j ∧ j≤N := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact ⟨(hi i).1,by have := (hi i).2; omega⟩
  have hrow := cell_sample_norm_sq he hN (univ.image idx) hi' b
  simp_rw [indexed_cell_rows] at hrow
  have hhalf := (eq_div_iff (by norm_num : (2:ℝ)≠0)).mpr ((mul_comm ..).trans hrow)
  rw [hhalf]
  exact hs

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_cell_bulk_sample

import RemoteCellBulkSample
import RemoteShellApproximationScale

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

private def gridCellMap {r m : ℕ} (N : ℕ) (X σ : ℝ) (t : Fin r → ℝ) (idx : Fin m → ℕ) :
    EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun z := WithLp.toLp 2 (fun i => smoothPrimeRow X σ t z (idx i*N))
  map_add' z v := by
    ext i
    change smoothPrimeRow X σ t (z+v) _ = smoothPrimeRow X σ t z _ + smoothPrimeRow X σ t v _
    simp only [smoothPrimeRow,PiLp.add_apply,add_mul,sum_add_distrib,mul_add]
  map_smul' a z := by
    ext i
    change smoothPrimeRow X σ t (a • z) _ = a*smoothPrimeRow X σ t z _
    simp only [smoothPrimeRow,PiLp.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
    ring

/-- On a subspace of the original grid, the actual selected prime sample has
the square-root lower bound from its diagonal minus a prescribed cell budget.
The lost dimension is bounded by a fraction of the number of cells. -/
theorem eventually_grid_cell_bulk_floor {D H η ε θ α : ℝ} (hD : 1≤D) (hH : 0≤H)
    (hη : 0<η) (hε : 0<ε) (hθ : 0<θ) (hα : 0<α) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ m : ℕ, (4114:ℝ)^2*(m:ℝ)*(L^η)^2 ≤ θ*ε^2*L^2 →
      ∀ idx : Fin m ↪ ℕ, (∀ i, 1 ≤ idx i ∧ 4*idx i≤N ∧ L^12≤(idx i:ℝ) ∧ (((idx i+1)*N:ℕ):ℝ)≤X) →
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ → σ≤1 → ∀ t : Fin r → ℝ, (∀ i, |t i|≤H*L) →
      ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)), (Module.finrank ℂ (_ ⧸ U):ℝ)≤θ*(m:ℝ) ∧ ∀ z∈U,
        let b (i : Fin m) := smoothPrimeRow X σ t z (idx i*N)
        Real.sqrt (∑ i,(cellDiagonal N (idx i)-ε*((N:ℝ)/L))*‖b i‖^2) ≤
          shellPrimeNorm (N:=N) (selectedCellPrimes N (univ.image idx))
            (longResidueCoeff X (fun i => line σ (t i)) z) + α*‖z‖ := by
  filter_upwards [eventually_cell_bulk_sample hη hε hθ,eventually_shell_sample_approx hD hH hα,
    eventually_ge_atTop (4:ℕ)] with N h hs hN
  intro inst he L X m hm idx hi r hr σ hσ hσ' t ht
  let I := univ.image idx
  let S := selectedCellPrimes N I
  obtain ⟨V,hcod,hV⟩ := h inst he m hm idx (fun i => ⟨(hi i).1,(hi i).2.1⟩)
  let F := gridCellMap N X σ t idx
  let G := V.mkQ.comp F
  refine ⟨LinearMap.ker G,?_,?_⟩
  · have hd : Module.finrank ℂ (_ ⧸ LinearMap.ker G) ≤ Module.finrank ℂ (_ ⧸ V) := by
      rw [G.quotKerEquivRange.finrank_eq]
      exact (LinearMap.range G).finrank_le
    exact (Nat.cast_le.mpr hd).trans hcod
  intro z hz b
  let B (j : ℕ) := smoothPrimeRow X σ t z (j*N)
  let f := longResidueCoeff X (fun i => line σ (t i)) z
  have hmem : F z∈V := by
    change V.mkQ (F z)=0 at hz
    exact (Submodule.Quotient.mk_eq_zero V).mp hz
  have hb := (abs_le.mp (hV B hmem)).1
  have henergy : (∑ i,(cellDiagonal N (idx i)-ε*((N:ℝ)/L))*‖b i‖^2) ≤
      (shellPrimeNorm (N:=N) S (fun p => B (p/N)))^2 := by
    simp only [sub_mul,sum_sub_distrib,←mul_sum]
    change -(ε*((N:ℝ)/L)*∑ i,‖b i‖^2) ≤
      (shellPrimeNorm (N:=N) S (fun p => B (p/N)))^2-∑ i,cellDiagonal N (idx i)*‖b i‖^2 at hb
    linarith only [hb]
  have hS (p : ℕ) (hp : p∈S) : p.Prime ∧ L^12≤((p/N:ℕ):ℝ) ∧ (p:ℝ)≤X := by
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    obtain ⟨hi',hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi'
    have hNp : 0<N := by omega
    have h₁ := (Nat.le_div_iff_mul_le hNp).mpr hl
    have h₂ := (Nat.div_lt_iff_lt_mul hNp).mpr hu
    have heq : p/N=idx i := by omega
    exact ⟨hp',heq.symm ▸ (hi i).2.2.1,(Nat.cast_le.mpr hu.le).trans (hi i).2.2.2⟩
  have hdiff := hs inst he r hr σ hσ hσ' t ht z S hS
  have he' := (abs_le.mp ((abs_norm_sub_norm_le ..).trans hdiff)).1
  change -(α*‖z‖) ≤ shellPrimeNorm (N:=N) S f - shellPrimeNorm (N:=N) S (fun p => B (p/N)) at he'
  have hroot := Real.sqrt_le_sqrt henergy
  rw [Real.sqrt_sq (show 0 ≤ shellPrimeNorm (N:=N) S (fun p => B (p/N)) from norm_nonneg _)] at hroot
  exact hroot.trans (by linarith only [he'])

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_grid_cell_bulk_floor

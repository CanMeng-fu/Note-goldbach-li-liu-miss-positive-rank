import RemoteSparseOddCellEnergy

noncomputable section
open Finset Filter ConditionalGoldbach LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

/-- The sparse-cell Gram bound applies to the original long prime rows, with
an arbitrarily small error in sample norm, uniformly over the grid. -/
theorem eventually_sparse_prime_sample_floor {D H ε η : ℝ} (hD : 1≤D) (hH : 0≤H) (hε : 0<ε) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ I : Finset ℕ, (∀ j∈I, 1≤j ∧ j^3≤N ∧ L^12≤(j:ℝ) ∧ (((j+1)*N:ℕ):ℝ)≤X) →
      65824*(I.card:ℝ)*L^η≤L → ∀ r : ℕ, (r:ℝ)≤2*L^2 →
      ∀ σ : ℝ, 0≤σ → σ≤1 → ∀ t : Fin r → ℝ, (∀ i,|t i|≤H*L) → ∀ z : EuclideanSpace ℂ (Fin r),
      Real.sqrt (((N:ℝ)/(16*L))*∑ j∈I,‖smoothPrimeRow X σ t z (j*N)‖^2) ≤
        shellPrimeNorm (N:=N) (selectedCellPrimes N I) (longResidueCoeff X (fun i => line σ (t i)) z) + ε*‖z‖ := by
  filter_upwards [eventually_sparse_odd_cell_energy hη,eventually_shell_sample_approx hD hH hε,
    eventually_ge_atTop (4:ℕ)] with N hgr happrox hN
  intro inst he L X I hI hsize r hr σ hσ hσ' t ht z
  let S := selectedCellPrimes N I
  let b (j : ℕ) := smoothPrimeRow X σ t z (j*N)
  let f := longResidueCoeff X (fun i => line σ (t i)) z
  have hS (p : ℕ) (hp : p∈S) : p.Prime ∧ L^12≤((p/N:ℕ):ℝ) ∧ (p:ℝ)≤X := by
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    have hNp : 0<N := by omega
    have h₁ := (Nat.le_div_iff_mul_le hNp).mpr hl
    have h₂ := (Nat.div_lt_iff_lt_mul hNp).mpr hu
    have heq : p/N=j := by omega
    obtain ⟨_,_,hlong,hmax⟩ := hI j hj
    exact ⟨hp',heq.symm ▸ hlong,(Nat.cast_le.mpr hu.le).trans hmax⟩
  have hs := hgr inst he I (fun j hj => ⟨(hI j hj).1,(hI j hj).2.1⟩) hsize b
  have hh := happrox inst he r hr σ hσ hσ' t ht z S hS
  have he' := (abs_le.mp ((abs_norm_sub_norm_le ..).trans hh)).1
  change -(ε*‖z‖) ≤ shellPrimeNorm (N:=N) S f - shellPrimeNorm (N:=N) S (fun p => b (p/N)) at he'
  have hroot := Real.sqrt_le_sqrt hs
  have hpos : 0 ≤ shellPrimeNorm (N:=N) (selectedCellPrimes N I) (fun p => b (p/N)) := norm_nonneg _
  rw [Real.sqrt_sq hpos] at hroot
  apply hroot.trans
  linarith only [he']

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_sparse_prime_sample_floor

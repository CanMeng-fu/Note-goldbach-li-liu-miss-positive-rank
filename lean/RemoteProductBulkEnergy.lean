import RemoteProductHeightEnergy
import RemoteColumnEnergyL2
import RemoteHilbertColumns

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

/-- A common subspace controls the height average of every linear
combination, with a constant independent of the number of columns. -/
theorem eventually_product_bulk_energy {u D θ : ℝ} (hu : 0<u) (hD : 1≤D) (hθ : 0<θ) :
    ∃ C : ℝ, 0<C ∧ ∀ K : ℝ, 0≤K → ∀ᶠ N : ℕ in atTop,
      ∀ (_ : NeZero N), Even N → GRH N →
      ∀ (r : ℕ) (t : Fin r → ℝ) (v : ℝ), (∀ j, |t j|≤K*Real.log N) → |v|≤1 →
        let S j y := oddSample (largePrimeLongSample N D (line (u/Real.log N) (t j+v*y)))
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (_ ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
          ∀ z ∈ W, (∫ y : ℝ, ‖∑ j,z j • S j y‖^2/(1+y^2)) ≤ C*(Real.log N)^2*‖z‖^2 := by
  obtain ⟨A,hA,hen⟩ := eventually_product_height_energy hu hD
  let B := Real.sqrt A
  let q := Real.sqrt θ
  have hB : 0<B := Real.sqrt_pos.mpr hA
  have hq : 0<q := Real.sqrt_pos.mpr hθ
  have hB2 : B^2=A := Real.sq_sqrt hA.le
  have hq2 : q^2=θ := Real.sq_sqrt hθ.le
  refine ⟨(B/q)^2,by positivity,?_⟩
  intro K hK
  filter_upwards [hen K hK,eventually_ge_atTop (2:ℕ)] with N hen hn
  intro inst he hg r t v ht hv S
  let L := Real.log N
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hmem (j : Fin r) : MemLp (cauchyWeightedColumn (S j)) 2 volume :=
    weighted_column_memLp ((continuous_large_prime_column N D (u/L)).comp
      (show Continuous (fun y : ℝ => t j+v*y) by fun_prop)) (hen inst he hg (t j) v (ht j) hv).1
  let G (j : Fin r) := (hmem j).toLp (cauchyWeightedColumn (S j))
  have hG (j : Fin r) : ‖G j‖≤B*L := by
    have h := (weighted_column_L2_norm_sq (hmem j)).trans_le (hen inst he hg (t j) v (ht j) hv).2
    change ‖G j‖^2≤A*L^2 at h
    have hs : ‖G j‖^2≤(B*L)^2 := by simpa only [mul_pow,hB2] using h
    exact (sq_le_sq₀ (norm_nonneg _) (mul_pos hB hL).le).mp hs
  obtain ⟨W,hd,hb⟩ := hilbert_column_norm_subspace G (M:=B*L/q) (by positivity) hG
  refine ⟨W,?_,?_⟩
  · rwa [show B*L/(B*L/q)=q by field_simp,hq2] at hd
  · intro z hz
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2
    change ‖∑ j,z j • (hmem j).toLp (cauchyWeightedColumn (S j))‖^2≤_ at hh
    rw [weighted_synthesis_norm_sq] at hh
    exact hh.trans_eq (by dsimp only [L]; ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_product_bulk_energy

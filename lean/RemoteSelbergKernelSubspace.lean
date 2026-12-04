import RemoteRieszFinitePoints

noncomputable section
open Complex Finset LiLiuPositiveRank LiLiuKernelIndex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Positivity of the weighted, shifted point kernel on a k-dimensional
coefficient space yields a frozen finite positive certificate. -/
theorem certificate_of_kernel_subspace {N r k : ℕ} [NeZero N]
    (s : Fin r ↪ Point N) (U : Submodule ℂ (EuclideanSpace ℂ (Fin r)))
    (hdim : k ≤ Module.finrank ℂ U) (t : ℝ)
    (hpos : ∀ z ∈ U, z ≠ 0 → 0 < (∑ i, ∑ j,
      z i * conj (z j) * ((1+(s i).val)*(1+conj (s j).val)) *
        (frozenHardyKernel N (s i).val (s j).val -
          (t:ℂ)*evaluationGram N (s i).val (s j).val)).re) :
    FinitePositiveCertificate N k t := by
  classical
  let b := Module.finBasis ℂ U
  let ix := Fin.castLEEmb hdim
  let v (l : Fin k) : EuclideanSpace ℂ (Fin r) := (b (ix l)).val
  have hli : LinearIndependent ℂ v :=
    (b.linearIndependent.map' U.subtype U.ker_subtype).comp ix ix.injective
  let w := fun l j => conj (v l j) * (1+conj (s j).val)
  apply (finitePositiveCertificate_iff_points t).mpr
  refine ⟨r,s,w,?_⟩
  intro x hx
  let z := ∑ l, conj (x l) • v l
  have hzU : z ∈ U := Submodule.sum_mem U fun l _ =>
    U.smul_mem _ (b (ix l)).property
  have hne : z ≠ 0 := by
    intro hz
    have hc := Fintype.linearIndependent_iff.mp hli (fun l => conj (x l)) hz
    have hx0 : x = 0 := funext fun l => by simpa using congrArg conj (hc l)
    simp [hx0] at hx
  have hz (i : Fin r) : z i = ∑ l, conj (x l) * v l i := by
    change (∑ l, conj (x l) • v l).ofLp i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have hw (i : Fin r) : (∑ l, x l * w l i) = conj (z i)*(1+conj (s i).val) := by
    simp only [w, hz, map_sum, map_mul, Complex.conj_conj, sum_mul]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  let K := fun i j => frozenHardyKernel N (s i).val (s j).val -
    (t:ℂ)*evaluationGram N (s i).val (s j).val
  change 0 < (∑ i, ∑ j, star (∑ l, x l*w l i)*((∑ l, x l*w l j)*K i j)).re
  have hentry (i j) :
      star (∑ l, x l*w l i)*((∑ l, x l*w l j)*K i j) =
      z i * conj (z j) * ((1+(s i).val)*(1+conj (s j).val)) * K i j := by
    simp only [hw, Complex.star_def, map_mul, Complex.conj_conj, map_add, map_one]
    ring
  simp_rw [hentry]
  exact hpos z hzU hne

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.certificate_of_kernel_subspace

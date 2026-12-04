import Quadratic
import RescaleTests

namespace LiLiuPositiveRank

open ConditionalGoldbach GoldbachSpectral435 MeasureTheory Set
open scoped Topology InnerProductSpace

/-- The square-root companion and its Mellin derivative vanish outside the
topological support of the original physical weight. -/
private theorem mellinD_companion_eq_zero {f : ℝ → ℝ} {u : ℝ}
    (hu : u ∉ tsupport f) : mellinD (companion f) u = 0 := by
  have hs : tsupport (companion f) ⊆ tsupport f :=
    tsupport_mul_subset_right (f := Real.sqrt) (g := f)
  have hout : u ∉ tsupport (companion f) := fun h => hu (hs h)
  simp [mellinD, image_eq_zero_of_notMem_tsupport hout, deriv_of_notMem_tsupport hout]

/-- An almost-everywhere representative at the common physical scale. -/
theorem testVector_eq_density_ae (N M : ℕ) (hm : 0 < M) (ha : alpha N < beta)
    (f : ℝ → ℝ) (hf : FiniteModelWeight f) :
    ∀ᵐ t ∂hardyMeasure (alpha N) beta,
      testVector N M hm f hf t =
        (((Real.sqrt (2 * Real.pi))⁻¹ * mellinD (companion f) (Real.exp (-t) / M) /
          hardyWeight (alpha N) beta t : ℝ) : ℂ) := by
  obtain ⟨σ, hσ, hβ⟩ := exists_between
    (max_lt ha (by norm_num [beta] : (0 : ℝ) < beta))
  have hs : 0 < σ := (le_max_right _ _).trans_lt hσ
  have hab : σ ∈ Ioo (alpha N) beta := ⟨(le_max_left _ _).trans_lt hσ, hβ⟩
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let g : ℝ → ℝ := fun t => c * mellinD (companion f) (Real.exp (-t) / M)
  have cf : ContDiff ℝ 3 (companion f) := (FiniteModel.companion_contDiff hf).of_le (by norm_num)
  have sf := FiniteModel.companion_support_subset hf
  have cg : Continuous g := by
    apply Continuous.const_mul
    apply (mellinD_contDiff_finite 2 cf).continuous.comp
    fun_prop
  have gs : HasCompactSupport g :=
    (finite_derivativeDensity_hasCompactSupport M hm _ _ _ hf.lower_pos sf).mul_left
  have rep : testVector N M hm f hf = weightedTestVector (alpha N) beta g cg gs := by
    apply ext_inner_right ℂ
    intro ψ
    change paperInner ψ _ = paperInner ψ _
    rw [← testVector_rep N M hm f hf σ hs hab ψ,
      finiteFunctionalValue_density M hm _ cf _ _ sf σ hs hab, weightedTestVector_pairing]
    dsimp only [g,c]
    push_cast
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    ring
  rw [rep]
  exact (weighted_test_memLp (alpha N) beta g cg gs).coeFn_toLp

/-- Disjoint physical supports give orthogonal Hardy vectors at the same
modulus and scale. -/
theorem testVector_inner_eq_zero_of_disjoint (N M : ℕ) (hm : 0 < M) (ha : alpha N < beta)
    (f g : ℝ → ℝ) (hf : FiniteModelWeight f) (hg : FiniteModelWeight g)
    (hd : Disjoint (tsupport f) (tsupport g)) :
    inner ℂ (testVector N M hm f hf) (testVector N M hm g hg) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [testVector_eq_density_ae N M hm ha f hf,
    testVector_eq_density_ae N M hm ha g hg] with t hft hgt
  rw [hft, hgt]
  by_cases hu : Real.exp (-t) / M ∈ tsupport f
  · have hv := Set.disjoint_left.mp hd hu
    simp [mellinD_companion_eq_zero hv]
  · simp [mellinD_companion_eq_zero hu]

#print axioms testVector_inner_eq_zero_of_disjoint

/-- A weight supported above the near-scale endpoint in far-scale
coordinates gives a vector orthogonal to every near-scale test. -/
theorem testVector_inner_eq_zero_of_remote_support {N d : ℕ} [NeZero N] (hd : 0 < d)
    (hl : Real.exp 10 < (N : ℝ)) (ha : alpha N < beta)
    (f g : ℝ → ℝ) (hf : FiniteModelWeight f) (hg : FiniteModelWeight g)
    (hs : tsupport g ⊆ Ioi ((N : ℝ)/(d*N : ℕ))) :
    inner ℂ (testVector N N (NeZero.pos N) f hf)
      (testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g hg) = 0 := by
  have hn := NeZero.pos N
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have nle : N ≤ d*N := by simpa using Nat.mul_le_mul_right N hd
  have ratio : ((d*N : ℕ) : ℝ)/N = d := by
    simp [show (N : ℝ) ≠ 0 by positivity]
  have endpoint : (N : ℝ)/(d*N : ℕ) = 1/d := by
    push_cast
    field_simp
  have enlarged := PhysicalTests.enlarge N N (d*N) hl hn nle f hf
  dsimp only at enlarged
  rw [ratio] at enlarged
  obtain ⟨hf', same⟩ := enlarged
  rw [← same]
  apply testVector_inner_eq_zero_of_disjoint _ _ _ ha _ _ hf' hg
  have hnear : tsupport (PhysicalTests.inflate (d : ℝ) f) ⊆ Iic (1/(d : ℝ)) := by
    apply closure_minimal _ isClosed_Iic
    intro u hu
    have hu' := hf.mem_support_unit (mul_ne_zero_iff.mp hu).2
    exact (le_div_iff₀ dp).mpr (by simpa [mul_comm] using hu'.2.le)
  apply Set.disjoint_left.mpr
  intro u hu hv
  have far := hs hv
  rw [endpoint] at far
  exact (not_lt_of_ge (Set.mem_Iic.mp (hnear hu))) (Set.mem_Ioi.mp far)

#print axioms testVector_inner_eq_zero_of_remote_support

end LiLiuPositiveRank

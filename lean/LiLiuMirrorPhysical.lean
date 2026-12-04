import LiLiuMirrorNorm

namespace LiLiuPositiveRank

open ArithmeticFunction Finset Filter

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]

theorem mirrorTest_reflect {r : ℕ} (x : Fin (2*r) → ℝ) (u : ℝ) :
    mirrorTest r x (1-u) = mirrorTest r x u := by
  unfold mirrorTest mirrorBump
  simp only [sub_sub_cancel, add_comm (mirrorCell r _ (1-u))]

/-- The two identities for the same real-linear map into the operator's Hilbert space. -/
def MirrorPhysicalIdentities (N k : ℕ) (σ : ℝ) (T : E →L[ℂ] E) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ k → ∃ J : (Fin (2*r) → ℝ) →ₗ[ℝ] E,
    ∀ x, let f := mirrorTest r x
         ‖J x‖ ^ 2 = physicalEnergy N f ∧
         (inner ℂ (J x) (T (J x))).re =
           σ * (∫ u : ℝ, f u * f (1-u)) -
           (∑ m ∈ (Ico 1 N).filter (fun m => Nat.Coprime m N),
             vonMangoldt m * vonMangoldt (N-m) * f ((m : ℝ)/N) *
               f (((N-m : ℕ) : ℝ)/N)) / N

theorem physicalTests_of_mirror_identities {N k : ℕ} (hN : 1 < N)
    {σ : ℝ} {T : E →L[ℂ] E} (hId : MirrorPhysicalIdentities N k σ T) :
    let A := ∫ v : ℝ, mirrorProfile v ^ 2
    let D := ∫ v : ℝ, deriv mirrorProfile v ^ 2
    let a := Real.exp 2 / (2 * Real.pi)
    PhysicalTests N k a (a * 256 * D / A) A σ T := by
  intro A D a r hr hrk
  obtain ⟨J, hJ⟩ := hId r hr hrk
  refine ⟨J, ?_⟩
  intro x hx
  let f := mirrorTest r x
  let W : ℕ → ℝ := fun m => if Nat.Coprime m N then f ((m : ℝ)/N) ^ 2 else 0
  obtain ⟨hNorm, hQuad⟩ := hJ x
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rw [hNorm]
    apply (mirrorTest_physicalEnergy_le hN hr x hx).trans_eq
    dsimp [a, A, D]
    ring
  · intro m _
    by_cases h : Nat.Coprime m N
    · change (if Nat.Coprime m N then f ((m : ℝ)/N) ^ 2 else 0) ≤ _
      rw [ite_eq_left h]
      exact mirrorTest_sq_le hr x hx _
    · change (if Nat.Coprime m N then f ((m : ℝ)/N) ^ 2 else 0) ≤ _
      rw [ite_eq_right h]
      exact div_nonneg (by positivity) mirror_mass_pos.le
  · intro m _ hm
    simp [W, f, mirrorTest_eq_zero_of_outside hr x hm]
  · have hMass : (∫ u : ℝ, f u * f (1-u)) = 1 := by
      simpa only [f, mirrorTest_reflect, ← sq, mirrorTest_mass hr] using hx
    have hSum :
        (∑ m ∈ (Ico 1 N).filter (fun m => Nat.Coprime m N),
          vonMangoldt m * vonMangoldt (N-m) * f ((m : ℝ)/N) * f (((N-m : ℕ) : ℝ)/N)) =
        ∑ m ∈ Ico 1 N, W m * vonMangoldt m * vonMangoldt (N-m) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases h : Nat.Coprime m N
      · have hreal : (N : ℝ) ≠ 0 := by positivity
        have href : (((N-m : ℕ) : ℝ)/N) = 1 - (m : ℝ)/N := by
          rw [Nat.cast_sub (Nat.le_of_lt (mem_Ico.mp hm).2), sub_div, div_self hreal]
        simp only [ite_eq_left h, W, href, f, mirrorTest_reflect]
        ring
      · simp [W, h]
    change (inner ℂ (J x) (T (J x))).re = σ * (∫ u : ℝ, f u * f (1-u)) - _ at hQuad
    rwa [hMass, mul_one, hSum] at hQuad

/-- At the frozen high cutoff the only test-map inputs are its exact norm and quadratic form. -/
theorem mirror_physical_high_cutoff_partial_rank :
    let A := ∫ v : ℝ, mirrorProfile v ^ 2
    let D := ∫ v : ℝ, deriv mirrorProfile v ^ 2
    let a := Real.exp 2 / (2 * Real.pi)
    let U := fun k : ℕ => a * (1 + 256 * (k : ℝ)^2 * D / A)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := singularSeries N
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
        (basis : HilbertBasis ℕ ℂ E) (μ : ℕ → ℝ) (T : E →L[ℂ] E),
        Summable (fun j => μ j ^ 2) → (∀ j, T (basis j) = (μ j : ℂ) • basis j) →
        trueCentralMass N ≤ A * σ / (32 * k) → MirrorPhysicalIdentities N k σ T →
        ∃ r : ℕ, c * Real.sqrt (k : ℝ) ≤ (r : ℝ) ∧
          ∃ ix : Fin r → ℕ, Function.Injective ix ∧
            ∀ i, σ / (4 * Real.sqrt (U k)) < μ (ix i) := by
  obtain ⟨c, hc, h⟩ := mirror_high_cutoff_partial_rank.{u}
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_gt_atTop 1] with N hRank hN
  dsimp only
  intro E _ _ _ _ basis μ T hs he hm hid
  exact hRank basis μ T hs he hm (physicalTests_of_mirror_identities hN hid)

end LiLiuPositiveRank

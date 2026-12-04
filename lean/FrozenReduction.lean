import KernelPositiveIndex

open LiLiuPositiveRank LiLiuKernelIndex MeasureTheory

namespace LiLiuFrozenReduction

/-- The frozen proposition with a specified number of indices at its original threshold. -/
def GoalAtRank (count : ℕ → ℕ) : Prop :=
by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let spectrum : (N : ℕ) → [NeZero N] → (HilbertBasis ℕ ℂ (H N)) → (ℕ → ℝ) → Prop :=
      fun N _ basis mu => ∃ T : H N →L[ℂ] H N,
        realizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
          Summable (fun j => mu j ^ 2) ∧
          (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j)
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let theta : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0
    let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let rankAtLeast : (ℕ → ℝ) → ℕ → ℝ → Prop := fun mu l t =>
      ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)
    let centralMass : ℕ → ℝ := fun N =>
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ =>
        (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        theta m * theta (N - m)) / N
    Multipliable twin ∧ 0 < mass ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
        localGRH N → centralMass N ≤ mass * sigma N / (32 * (k N : ℝ)) →
        ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ), spectrum N basis mu ∧
          rankAtLeast mu (count (k N)) (sigma N / (4 * Real.sqrt (U (k N))))

/-- The entire unchanged proposition taken from the task JSON. -/
def Goal : Prop := GoalAtRank id

noncomputable def cutoff (N : ℕ) : ℝ :=
  let k := max 1 ⌊(Real.log N)^2⌋₊
  let A := ∫ u : ℝ, mirrorProfile u ^ 2
  let D := ∫ u : ℝ, deriv mirrorProfile u ^ 2
  singularSeries N / (4 * Real.sqrt (Real.exp 2 / (2 * Real.pi) * (1 + 256 * (k : ℝ)^2 * D / A)))

theorem cutoff_pos (N : ℕ) : 0 < cutoff N := by
  obtain ⟨σ₀, h₀, hFloor⟩ := frozen_product_and_floor.2
  have hσ := h₀.trans_le (hFloor N)
  have hA := mirror_mass_pos
  have hD := mirror_energy_pos
  dsimp [cutoff]
  positivity

/-- This uniform finite matrix condition has no unknown operator or eigenbasis. -/
def Certificates : Prop :=
  ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
    frozenLocalGRH N →
    trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2) * singularSeries N /
      (32 * ((max 1 ⌊(Real.log N)^2⌋₊ : ℕ) : ℝ)) →
    FinitePositiveCertificate N (max 1 ⌊(Real.log N)^2⌋₊) (cutoff N)

theorem original_iff_certificates : Goal ↔ Certificates := by
  constructor
  · rintro ⟨_, _, N₀, full⟩
    refine ⟨N₀, ?_⟩
    intro N instN hn he hl hg hm
    obtain ⟨hlarge, _, ha⟩ := ConditionalGoldbach.large_parameters hl
    obtain ⟨b, μ, ⟨T, ht, _, _, hs, hdiag⟩, hcount⟩ := full N hn he hl hg hm
    exact (rank_iff_kernel_certificate (by omega) hg ha b μ T ht hdiag hs (cutoff_pos N)).mp hcount
  · rintro ⟨N₀, cert⟩
    refine ⟨frozen_product_and_floor.1, mirror_mass_pos, N₀, ?_⟩
    intro N instN hn he hl hg hm
    obtain ⟨hlarge, _, ha⟩ := ConditionalGoldbach.large_parameters hl
    obtain ⟨b, μ, T, hT, hc, hsa, hs, hd⟩ := LiLiuHardyBridge.actual_spectrum_of_localGRH N hl hg
    exact ⟨b, μ, ⟨T, hT, hc, hsa, hs, hd⟩,
      (rank_iff_kernel_certificate (by omega) hg ha b μ T hT hd hs (cutoff_pos N)).mpr
        (cert N hn he hl hg hm)⟩

end LiLiuFrozenReduction

#print axioms LiLiuFrozenReduction.original_iff_certificates

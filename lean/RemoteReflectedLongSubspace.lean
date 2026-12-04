import RemoteUniformWindowMass
import RemoteReflectedDiagonalScale

noncomputable section
open Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- Uniform removal of the reflected diagonal band. The error and relative
codimension may be prescribed independently, before the common height is chosen. -/
theorem eventually_reflected_long_subspace {D κ θ a : ℝ} (hD : 1≤D) (hκ : 0<κ)
    (hκ' : κ<1) (hθ : 0<θ) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (r : ℕ) (t : Fin r → ℝ),
      ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (_ ⧸ U):ℝ) ≤ θ*r ∧
        ∀ z∈U, ∀ v σ : ℝ, 0≤σ → ∀ w : ℕ → ℕ → ℝ,
          (∀ p q, |w p q|≤1) →
          (∀ p q, w p q≠0 → reflectedNear N (reflectionWidth N κ) p q) →
          |weightedPrimeOff N D (fun i => line σ (t i+v)) z w| ≤ a*(Real.log N)^2*‖z‖^2 := by
  classical
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_reflected_diagonal_mass hD hκ hκ' (show 0<a*θ/2 by positivity),
    hl.eventually_ge_atTop 1] with N hmass hL1
  intro he r t
  let L := Real.log N
  let mask (p q : ℕ) : ℝ := if reflectedNear N (reflectionWidth N κ) p q then 1 else 0
  have hs (p q : ℕ) : mask p q≠0 ↔ reflectedNear N (reflectionWidth N κ) p q := by
    by_cases h : reflectedNear N (reflectionWidth N κ) p q <;> simp [mask,h]
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hX : 1<Real.exp (D*L) := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hL)
  obtain ⟨U,hcod,hU⟩ := uniform_off_of_window_mass hX (show 0<a*L^2 by positivity) t mask
  have hb := hmass he mask (fun p q => (hs p q).1)
  refine ⟨U,?_,fun z hz v σ hσ w hw h => hU z hz v σ hσ w hw (fun p q hpq => (hs p q).2 (h p q hpq))⟩
  apply (mul_le_mul_iff_left₀ (show 0<a*L^2 by positivity)).mp
  calc
    _ ≤ 2*(r:ℝ)*windowPairMass N D mask := hcod
    _ ≤ 2*(r:ℝ)*(a*θ/2*L^2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_reflected_long_subspace

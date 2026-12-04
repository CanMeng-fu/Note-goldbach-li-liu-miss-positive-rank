import RemoteSelbergPowerTransfer
import RemoteSelbergSignedForm
import RemoteSelbergKernelSubspace
import RemoteSelbergLongResidues
import FrozenReduction

noncomputable section
open Filter MeasureTheory LiLiuPositiveRank LiLiuKernelIndex LiLiuFrozenReduction LiLiuRemoteReflection
open ConditionalGoldbach (line)
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Test a fixed power of N using only finite prime-power correlations on the
arithmetic side. The full diagonal, continuous model and Hardy cost are included. -/
def PowerGridSurplus (N k : ℕ) [NeZero N] (D c K η τ : ℝ) : Prop :=
  ∃ (s : Fin (2*k) ↪ Point N) (t : Fin (2*k) → ℝ),
    (∀ j, (s j).val = line (c/Real.log N) (t j)) ∧ (∀ j, |t j| ≤ K*Real.log N) ∧
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin (2*k))),
      k + k/4 ≤ Module.finrank ℂ U ∧ ∀ z ∈ U, z ≠ 0 →
        η*(Real.log N)^2*‖z‖^2 <
          longResidueEnergy N D (fun j => (s j).val) z - gridDeduction N s τ z

theorem fixed_power_frozen_certificate {c K η : ℝ} (hc : 12 ≤ c) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → frozenLocalGRH N →
      ∀ (k : ℕ) (τ : ℝ), PowerGridSurplus N k D c K η τ → FinitePositiveCertificate N k τ := by
  obtain ⟨D,hD,htransfer⟩ := fixed_power_form_transfer hc hK (show (0:ℝ) < 1/8 by norm_num) hη
  refine ⟨D,hD,?_⟩
  filter_upwards [htransfer,eventually_ge_atTop (4:ℕ)] with N htr hN
  intro inst he hg k τ h
  obtain ⟨s,t,hs,ht,U,hU,hpos⟩ := h
  obtain ⟨W,hcod,hw⟩ := htr inst he hg (2*k) t ht
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin (2*k)) ⧸ W) ≤ k/4 := by
    push_cast at hcod
    have hcast : (4:ℝ)*(Module.finrank ℂ (EuclideanSpace ℂ (Fin (2*k)) ⧸ W):ℝ) ≤ k := by
      linarith only [hcod]
    have hn : 4*Module.finrank ℂ (EuclideanSpace ℂ (Fin (2*k)) ⧸ W) ≤ k := by exact_mod_cast hcast
    omega
  have hdim : k ≤ Module.finrank ℂ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin (2*k)))) := by
    have h₁ := U.finrank_sup_add_finrank_inf_eq W
    have h₂ := (U ⊔ W).finrank_le
    have h₃ := W.finrank_quotient_add_finrank
    omega
  apply certificate_of_kernel_subspace s (U ⊓ W) hdim τ
  intro z hz hz0
  rw [← signed_form_eq hN s τ z]
  have heq := hw (gridDeduction N s τ) z hz.2
  dsimp only at heq
  simp_rw [← hs] at heq
  rw [long_synthesis_eq_residues he hN] at heq
  linarith only [(abs_le.mp heq).1, hpos z hz.1 hz0]

/-- A sufficient signed arithmetic estimate at the original threshold and count.
Its cutoff exponent is independent of the exceptional modulus. -/
theorem fixed_power_surplus_suffices {c K η : ℝ} (hc : 12 ≤ c) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        PowerGridSurplus N k D c K η (cutoff N)) → Goal) := by
  obtain ⟨D,hD,hcert⟩ := fixed_power_frozen_certificate hc hK hη
  refine ⟨D,hD,?_⟩
  intro hsum
  apply original_iff_certificates.mpr
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hcert.and hsum)
  refine ⟨n,?_⟩
  intro N inst hN he hl hg hm
  exact (hn N hN).1 inst he hg _ _ ((hn N hN).2 inst he hl hg hm)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.fixed_power_frozen_certificate
#print axioms LiLiuRemoteSelberg.fixed_power_surplus_suffices

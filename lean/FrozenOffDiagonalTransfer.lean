import RemoteDiagonalLoss
import FrozenFarPowerGrid

noncomputable section
open Filter MeasureTheory Finset LiLiuKernelIndex LiLiuPositiveRank LiLiuFrozenReduction
open LiLiuRemoteReflection
open ConditionalGoldbach (line Character logDerivative)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def exactSignedForm {N r : ℕ} [NeZero N] (s : Fin r ↪ Point N) (τ : ℝ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  (∑ i, ∑ j, z i*conj (z j)*((1+(s i).val)*(1+conj (s j).val))*
    (frozenHardyKernel N (s i).val (s j).val-(τ:ℂ)*evaluationGram N (s i).val (s j).val)).re

private theorem codim_inf {r : ℕ} (V W : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    Module.finrank ℂ (_ ⧸ V ⊓ W) ≤ Module.finrank ℂ (_ ⧸ V) + Module.finrank ℂ (_ ⧸ W) := by
  have h₁ := V.finrank_sup_add_finrank_inf_eq W
  have h₂ := (V ⊔ W).finrank_le
  have h₃ := V.finrank_quotient_add_finrank
  have h₄ := W.finrank_quotient_add_finrank
  have h₅ := (V ⊓ W).finrank_quotient_add_finrank
  omega

/-- Low interactions below the variable cutoff cost an arbitrarily small
fraction of dimension at the scale of the squared logarithm. -/
def LowCutControlled (J : ℕ → ℕ) : Prop :=
  ∀ {η θ : ℝ}, 0 < η → 0 < θ → ∀ᶠ N : ℕ in atTop, Even N →
    ∀ {r : ℕ} {X : ℝ}, 1 < X → ∀ s : Fin r → ℂ, (∀ j, 0 ≤ (s j).re) →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, |lowOffDiagonal N (J N) X s z| ≤ η*(Real.log N)^2*‖z‖^2

theorem lowMax_controlled : LowCutControlled lowMax := by
  intro η θ hη hθ
  filter_upwards [eventually_low_offDiagonal hη hθ,
    eventually_low_scale zero_lt_one hη hθ] with N h hscale
  intro _ r X hX s hs
  exact h (lowMax N) hscale.1 le_rfl hX s hs

def OffDiagonalComparisonAt (J : ℕ → ℕ) (D c K θ η : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → frozenLocalGRH N →
      ∀ (r : ℕ) (s : Fin r ↪ Point N) (t : Fin r → ℝ),
        (∀ j, (s j).val = line (c/Real.log N) (t j)) → (∀ j, |t j| ≤ K*Real.log N) →
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
          ∀ (τ : ℝ) (z : EuclideanSpace ℂ (Fin r)), z ∈ W →
            |exactSignedForm s τ z - (farOffDiagonal N (J N) D (fun j => (s j).val) z -
              modelHardyDeduction N s τ z)| ≤ η*(Real.log N)^2*‖z‖^2

theorem offDiagonal_comparison_of_parts (J : ℕ → ℕ) (hJ : LowCutControlled J)
    {D c K θ η : ℝ} (hD1 : 1≤D) (hθ : 0<θ) (hη : 0<η)
    (htr : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ConditionalGoldbach.GRH N →
      ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j|≤K*Real.log N) →
        let s (j : Fin r) := line (c/Real.log N) (t j)
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (_ ⧸ W):ℝ) ≤ (r:ℝ)*(θ/3) ∧
          ∀ F : EuclideanSpace ℂ (Fin r) → ℝ, ∀ z ∈ W,
            |(‖∑ j,z j • oddSample (fun χ : Character N => logDerivative χ (s j))‖^2-F z)-
             (‖∑ j,z j • oddSample (longSample N D (s j))‖^2-F z)| ≤
              (η/3)*(Real.log N)^2*‖z‖^2)
    (hdiag : ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (t : Fin r → ℝ),
      let s (j : Fin r) := line (c/Real.log N) (t j)
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (_ ⧸ W):ℝ) ≤ (r:ℝ)*(θ/3) ∧
        ∀ z ∈ W, |analyticDiagonal N s z-finiteDiagonal N (Real.exp (D*Real.log N)) s z|
          ≤ (η/3)*(Real.log N)^2*‖z‖^2) :
    OffDiagonalComparisonAt J D c K θ η := by
  unfold OffDiagonalComparisonAt
  filter_upwards [htr,hdiag,hJ (show 0<η/3 by positivity) (show 0<θ/3 by positivity),
    eventually_ge_atTop (4:ℕ)] with N ht hd hl hN
  intro inst he hg r s t hs hheight
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1 < Real.exp (D*Real.log N) := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hlog)
  have hre (j : Fin r) : 0 ≤ (s j).val.re := ((one_div_pos.mpr hlog).trans (s j).2.1).le
  obtain ⟨V,hV,eV⟩ := ht inst he hg r t hheight
  obtain ⟨U,hU,eU⟩ := hd r t
  obtain ⟨Y,hY,eY⟩ := hl he hX (fun j => (s j).val) hre
  refine ⟨(V ⊓ U) ⊓ Y,?_,?_⟩
  · have hh := (codim_inf (V ⊓ U) Y).trans (Nat.add_le_add_right (codim_inf V U) _)
    have hh' : (Module.finrank ℂ (_ ⧸ (V ⊓ U) ⊓ Y):ℝ) ≤
        (Module.finrank ℂ (_ ⧸ V):ℝ)+Module.finrank ℂ (_ ⧸ U)+Module.finrank ℂ (_ ⧸ Y) := by
      exact_mod_cast hh
    linarith only [hh',hV,hU,hY]
  · intro τ z hz
    have h₁ := eV (gridDeduction N s τ) z hz.1.1
    have h₂ := eU z hz.1.2
    have h₃ := eY z hz.2
    dsimp only at h₁ h₂
    simp_rw [← hs] at h₁ h₂
    rw [signed_form_eq hN s τ z,long_synthesis_eq_residues he hN] at h₁
    change |exactSignedForm s τ z - (_ - _)| ≤ _ at h₁
    have hsplit := long_sub_low_eq_far (N:=N) (J N) D hX (fun j => (s j).val) z
    rw [far_eq_finite_add_off hN] at hsplit
    rw [grid_eq_analytic_add_model] at h₁
    obtain ⟨ha,hb⟩ := abs_le.mp h₁
    obtain ⟨hc',hd'⟩ := abs_le.mp h₂
    obtain ⟨he',hf'⟩ := abs_le.mp h₃
    apply abs_le.mpr
    constructor <;> linarith only [ha,hb,hc',hd',he',hf',hsplit]

/-- Two-sided comparison with the exact signed form above a controlled cutoff. -/
theorem frozen_offDiagonal_transfer_at (J : ℕ → ℕ) (hJ : LowCutControlled J)
    {c K θ η : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ OffDiagonalComparisonAt J D c K θ η := by
  have hθ' : 0 < θ/3 := by positivity
  have hη' : 0 < η/3 := by positivity
  obtain ⟨D₀,hD₀,hdiag⟩ := eventually_diagonal_loss hc hθ' hη'
  obtain ⟨D,hD,htr⟩ := fixed_power_form_transfer_positive hc hK hθ' hη' D₀
  exact ⟨D,hD₀.trans hD,offDiagonal_comparison_of_parts J hJ (hD₀.trans hD) hθ hη htr (hdiag D hD)⟩

/-- The original transfer at the square-root-logarithmic cutoff. -/
theorem frozen_offDiagonal_transfer {c K θ η : ℝ} (hc : 12 ≤ c) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → frozenLocalGRH N →
      ∀ (r : ℕ) (s : Fin r ↪ Point N) (t : Fin r → ℝ),
        (∀ j, (s j).val = line (c/Real.log N) (t j)) → (∀ j, |t j| ≤ K*Real.log N) →
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
          ∀ (τ : ℝ) (z : EuclideanSpace ℂ (Fin r)), z ∈ W →
            |exactSignedForm s τ z - (farOffDiagonal N (lowMax N) D (fun j => (s j).val) z -
              modelHardyDeduction N s τ z)| ≤ η*(Real.log N)^2*‖z‖^2 :=
  frozen_offDiagonal_transfer_at lowMax lowMax_controlled (by linarith) hK hθ hη

def OffDiagonalSurplusAt (J : ℕ → ℕ) (N k : ℕ) [NeZero N] (D c K θ η τ : ℝ) : Prop :=
  ∃ (s : Fin (2*k) ↪ Point N) (t : Fin (2*k) → ℝ),
    (∀ j, (s j).val = line (c/Real.log N) (t j)) ∧ (∀ j, |t j| ≤ K*Real.log N) ∧
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin (2*k))),
      k + ⌊((2*k:ℕ):ℝ)*θ⌋₊ ≤ Module.finrank ℂ U ∧ ∀ z ∈ U, z ≠ 0 →
        η*(Real.log N)^2*‖z‖^2 <
          farOffDiagonal N (J N) D (fun j => (s j).val) z - modelHardyDeduction N s τ z

def OffDiagonalSurplus (N k : ℕ) [NeZero N] (D c K θ η τ : ℝ) : Prop :=
  OffDiagonalSurplusAt lowMax N k D c K θ η τ

theorem offDiagonal_surplus_of_comparison (J : ℕ → ℕ) {D c K θ η : ℝ}
    (ht : OffDiagonalComparisonAt J D c K θ η) :
    (∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        OffDiagonalSurplusAt J N k D c K θ η (cutoff N)) → Goal := by
  unfold OffDiagonalComparisonAt at ht
  intro hfar
  apply original_iff_certificates.mpr
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (ht.and hfar)
  refine ⟨n₀,?_⟩
  intro N inst hn he hl hg hm
  let k := max 1 ⌊(Real.log N)^2⌋₊
  obtain ⟨s,t,hs,hheight,U,hU,hpos⟩ := (h₀ N hn).2 inst he hl hg hm
  obtain ⟨W,hcod,hform⟩ := (h₀ N hn).1 inst he hg (2*k) s t hs hheight
  have hnc := Nat.le_floor hcod
  have hdim : k ≤ Module.finrank ℂ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin (2*k)))) := by
    have h₁ := U.finrank_sup_add_finrank_inf_eq W
    have h₂ := (U ⊔ W).finrank_le
    have h₃ := W.finrank_quotient_add_finrank
    change k+_ ≤ Module.finrank ℂ U at hU
    dsimp only [k] at *
    omega
  apply certificate_of_kernel_subspace s (U ⊓ W) hdim (cutoff N)
  intro z hz hz0
  change 0 < exactSignedForm s (cutoff N) z
  linarith only [(abs_le.mp (hform (cutoff N) z hz.2)).1,hpos z hz.1 hz0]

theorem offDiagonal_surplus_suffices_at (J : ℕ → ℕ) (hJ : LowCutControlled J)
    {c K θ η : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        OffDiagonalSurplusAt J N k D c K θ η (cutoff N)) → Goal) := by
  obtain ⟨D,hD,ht⟩ := frozen_offDiagonal_transfer_at J hJ hc hK hθ hη
  exact ⟨D,hD,offDiagonal_surplus_of_comparison J ht⟩

theorem offDiagonal_surplus_suffices {c K θ η : ℝ} (hc : 12 ≤ c) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        OffDiagonalSurplus N k D c K θ η (cutoff N)) → Goal) :=
  offDiagonal_surplus_suffices_at lowMax lowMax_controlled (by linarith) hK hθ hη

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.lowMax_controlled
#print axioms LiLiuRemoteSelberg.frozen_offDiagonal_transfer_at
#print axioms LiLiuRemoteSelberg.offDiagonal_surplus_suffices_at
#print axioms LiLiuRemoteSelberg.frozen_offDiagonal_transfer
#print axioms LiLiuRemoteSelberg.offDiagonal_surplus_suffices

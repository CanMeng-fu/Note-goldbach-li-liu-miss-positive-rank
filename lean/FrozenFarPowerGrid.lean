import FrozenPowerGrid
import RemoteLowRemoval
import RemoteLowScale

noncomputable section
open Filter MeasureTheory LiLiuPositiveRank LiLiuKernelIndex LiLiuFrozenReduction
open ConditionalGoldbach (line)
open scoped Topology

namespace LiLiuRemoteSelberg

theorem eventually_low_offDiagonal {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, 1 ≤ H → H ≤ lowMax N → ∀ {r : ℕ} {X : ℝ}, 1 < X →
      ∀ s : Fin r → ℂ, (∀ j, 0 ≤ (s j).re) →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, |lowOffDiagonal N H X s z| ≤ η*(Real.log N)^2*‖z‖^2 := by
  obtain ⟨B,hB,h⟩ := low_offDiagonal_dimension
  filter_upwards [eventually_low_scale hB hη hθ,eventually_ge_atTop (2:ℕ)] with N hscale hn
  intro H hH hH' r X hX s hs
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hpos : 0 < η*(Real.log N)^2 := by positivity
  obtain ⟨W,hcod,hform⟩ := h (by omega : 0<N) hH hX hpos s hs
  refine ⟨W,?_,hform⟩
  apply (mul_le_mul_iff_left₀ hpos).mp
  have he := mul_le_mul_of_nonneg_left (hscale.2 H hH hH') (Nat.cast_nonneg r : (0:ℝ)≤r)
  linarith only [he,hcod]

/-- Only off-diagonal correlations with at least one argument exceeding
N*floor(sqrt(log N)) are retained. The finite diagonal remains in the form. -/
def FarPowerGridSurplus (N k : ℕ) [NeZero N] (D c K η τ : ℝ) : Prop :=
  ∃ (s : Fin (2*k) ↪ Point N) (t : Fin (2*k) → ℝ),
    (∀ j, (s j).val = line (c/Real.log N) (t j)) ∧ (∀ j, |t j| ≤ K*Real.log N) ∧
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin (2*k))),
      k + k/2 ≤ Module.finrank ℂ U ∧ ∀ z ∈ U, z ≠ 0 →
        2*η*(Real.log N)^2*‖z‖^2 <
          farResidueEnergy N (lowMax N) D (fun j => (s j).val) z -
          gridDeduction N s τ z

theorem eventually_far_surplus_implies {η D c K : ℝ} (hη : 0 < η) (hD : 1 ≤ D) (hc : 12 ≤ c) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N) (k : ℕ) (τ : ℝ),
      FarPowerGridSurplus N k D c K η τ → PowerGridSurplus N k D c K η τ := by
  have hθ : (0:ℝ) < 1/8 := by norm_num
  filter_upwards [eventually_low_offDiagonal hη hθ, eventually_low_scale zero_lt_one hη hθ,
    eventually_ge_atTop (2:ℕ)] with N hlow hscale hn
  intro inst k τ h
  obtain ⟨s,t,hs,ht,U,hU,hmargin⟩ := h
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1 < Real.exp (D*Real.log N) := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hlog)
  have hre (j : Fin (2*k)) : 0 ≤ (s j).val.re := by
    rw [hs]
    simpa only [ConditionalGoldbach.line,Complex.add_re,Complex.ofReal_re,
      Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] using
      (div_nonneg (by linarith : 0 ≤ c) hlog.le)
  obtain ⟨W,hcod,hform⟩ := hlow (lowMax N) hscale.1 le_rfl hX (fun j => (s j).val) hre
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin (2*k)) ⧸ W) ≤ k/4 := by
    push_cast at hcod
    have h' : (4:ℝ)*(Module.finrank ℂ (EuclideanSpace ℂ (Fin (2*k)) ⧸ W):ℝ) ≤ k := by
      linarith only [hcod]
    have h'' : 4*Module.finrank ℂ (EuclideanSpace ℂ (Fin (2*k)) ⧸ W) ≤ k := by exact_mod_cast h'
    omega
  refine ⟨s,t,hs,ht,U ⊓ W,?_,?_⟩
  · have h₁ := U.finrank_sup_add_finrank_inf_eq W
    have h₂ := (U ⊔ W).finrank_le
    have h₃ := W.finrank_quotient_add_finrank
    omega
  · intro z hz hz0
    have hfar := hmargin z hz.1 hz0
    rw [← long_sub_low_eq_far (N:=N) (lowMax N) D hX (fun j => (s j).val) z] at hfar
    linarith only [hfar,(abs_le.mp (hform z hz.2)).1]

/-- A fixed-power finite arithmetic sufficient condition for the exact frozen
goal, after removing all distinct low equal- and opposite-residue pairs. -/
theorem far_power_surplus_suffices {c K η : ℝ} (hc : 12 ≤ c) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        FarPowerGridSurplus N k D c K η (cutoff N)) → Goal) := by
  obtain ⟨D,hD,h⟩ := fixed_power_surplus_suffices hc hK hη
  refine ⟨D,hD,?_⟩
  intro hfar
  apply h
  filter_upwards [hfar,eventually_far_surplus_implies (K:=K) hη hD hc] with N hf hb
  intro inst he hl hg k hm
  exact hb inst k _ (hf inst he hl hg hm)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_low_offDiagonal
#print axioms LiLiuRemoteSelberg.far_power_surplus_suffices

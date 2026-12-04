import FrozenOffDiagonalTransfer
import RemoteFrozenModelGain
import RemoteFrozenRegularGrid
import RemoteHardyTraceSmall

noncomputable section
open MeasureTheory Filter Finset LiLiuPositiveRank LiLiuKernelIndex LiLiuFrozenReduction
open scoped ComplexConjugate Topology

namespace LiLiuRemoteSelberg

/-- Only unequal prime-power pairs occur in this arithmetic hypothesis. -/
def FarArithmeticFloorWith (d : ℝ) (J : ℕ → ℕ) (N k : ℕ) (D c : ℝ) : Prop :=
  let r := 2*k
  let s := fun j : Fin r => gridPoint c (Real.log N) j
  ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    k+⌊(r:ℝ)*d⌋₊ ≤ Module.finrank ℂ U ∧ ∀ z ∈ U,
      -(modelGain c/4)*(Real.log N)^2*‖z‖^2 ≤ farOffDiagonal N (J N) D s z

abbrev FarArithmeticFloorAt := FarArithmeticFloorWith (1/4)

abbrev FarArithmeticFloor := FarArithmeticFloorAt lowMax

theorem finrank_intersect_loss {r : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    Module.finrank ℂ U ≤ Module.finrank ℂ (U ⊓ V : Submodule ℂ _) +
      Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V) := by
  have h₁ := U.finrank_sup_add_finrank_inf_eq V
  have h₂ := (U ⊔ V).finrank_le
  have h₃ := V.finrank_quotient_add_finrank
  omega

/-- A fixed finite arithmetic sum at an explicitly negative floor suffices
for all k eigenindices at the unchanged platform cutoff. -/
theorem far_arithmetic_floor_suffices_with {d : ℝ} (hd : 0<d) (J : ℕ → ℕ) (hJ : LowCutControlled J) {c : ℝ} (hc1 : 1<c) :
    ∃ D : ℝ, 1 ≤ D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        FarArithmeticFloorWith d J N k D c) → Goal) := by
  have hc0 := zero_lt_one.trans hc1
  let g := modelGain c
  have hg : 0<g := modelGain_pos hc0
  let θ : ℝ := d/4
  have hθ : 0<θ := by dsimp [θ]; positivity
  obtain ⟨D,hD,hcriterion⟩ := offDiagonal_surplus_suffices_at J hJ hc0 (K:=4*Real.pi*c)
    (by positivity) hθ (show 0<g/8 by positivity)
  refine ⟨D,hD,?_⟩
  intro hfar
  apply hcriterion
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hfar,eventually_negativeContinuedModel_lower hc0 hθ,
    eventually_hardy_trace_small hc1 (show 0<g/4 by positivity) hθ,
    eventually_twice_frozen_rank_le,hlog.eventually_gt_atTop (8*c)] with N hf hm hh hrange hL
  intro inst he hlarge hgrh
  dsimp only
  intro hcentral
  let L := Real.log (N:ℝ)
  let k := max 1 ⌊L^2⌋₊
  let r := 2*k
  have hLp : 0<L := lt_trans (mul_pos (by norm_num) hc0) hL
  have hr : (r:ℝ) ≤ 2*L^2 := hrange
  let s := regularEmbedding r hc1 hL
  let p := fun i : Fin r => gridPoint c L i
  obtain ⟨M,hM,eM⟩ := hm he r hr
  obtain ⟨H,hH,eH⟩ := hh r hr
  obtain ⟨U,hU,eU⟩ := hf inst he hlarge hgrh hcentral
  change k+⌊(r:ℝ)*d⌋₊ ≤ Module.finrank ℂ U at hU
  refine ⟨s,fun j => gridHeight c L j,fun _ => rfl,gridHeight_le hc0 hLp hr,(U ⊓ M) ⊓ H,?_,?_⟩
  · have hbudget : ⌊(r:ℝ)*θ⌋₊ + Module.finrank ℂ (_ ⧸ M) +
        Module.finrank ℂ (_ ⧸ H) ≤ ⌊(r:ℝ)*d⌋₊ := by
      apply Nat.le_floor
      push_cast
      have hround := Nat.floor_le (show 0≤(r:ℝ)*θ by positivity)
      dsimp only [θ] at hround hM hH ⊢
      nlinarith only [hround,hM,hH,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hd.le]
    have h1 := finrank_intersect_loss U M
    have h2 := finrank_intersect_loss (U ⊓ M) H
    change k+⌊(r:ℝ)*θ⌋₊ ≤ Module.finrank ℂ ((U ⊓ M) ⊓ H : Submodule ℂ _)
    dsimp only [r,k,L] at *
    omega
  · intro z hz hz0
    have hm' := eM z hz.1.2
    have hh' := eH z hz.2
    have hf' := eU z hz.1.1
    let m := (∑ i, ∑ j, z i*conj (z j)*(-ConditionalGoldbach.continuedModel N (p i) (conj (p j)))).re
    let h := (∑ i, ∑ j, z i*conj (z j)*hardyGridMatrix N c r i j).re
    have hsplit : modelHardyDeduction N s (cutoff N) z = -m+h := by
      change (∑ i, ∑ j, z i*conj (z j)*(ConditionalGoldbach.continuedModel N (p i) (conj (p j))+
        hardyGridMatrix N c r i j)).re = _
      simp only [m,h,mul_add,sum_add_distrib,mul_neg,sum_neg_distrib,Complex.add_re,Complex.neg_re,neg_neg]
    change g*L^2*‖z‖^2 ≤ m at hm'
    change h ≤ g/4*L^2*‖z‖^2 at hh'
    change -(g/4)*L^2*‖z‖^2 ≤ farOffDiagonal N (J N) D p z at hf'
    change g/8*L^2*‖z‖^2 < farOffDiagonal N (J N) D p z-modelHardyDeduction N s (cutoff N) z
    rw [hsplit]
    have hp : 0<g*L^2*‖z‖^2 := mul_pos (mul_pos hg (sq_pos_of_pos hLp)) (sq_pos_of_pos (norm_pos_iff.mpr hz0))
    linarith only [hm',hh',hf',hp]

theorem far_arithmetic_floor_suffices_at (J : ℕ → ℕ) (hJ : LowCutControlled J) {c : ℝ} (hc1 : 1<c) :
    ∃ D : ℝ, 1 ≤ D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        FarArithmeticFloorAt J N k D c) → Goal) :=
  far_arithmetic_floor_suffices_with (by norm_num : (0:ℝ)<1/4) J hJ hc1

theorem far_arithmetic_floor_suffices {c : ℝ} (hc : 12 ≤ c) :
    ∃ D : ℝ, 1 ≤ D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        FarArithmeticFloor N k D c) → Goal) :=
  far_arithmetic_floor_suffices_at lowMax lowMax_controlled (by linarith)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.far_arithmetic_floor_suffices_with
#print axioms LiLiuRemoteSelberg.far_arithmetic_floor_suffices_at
#print axioms LiLiuRemoteSelberg.far_arithmetic_floor_suffices

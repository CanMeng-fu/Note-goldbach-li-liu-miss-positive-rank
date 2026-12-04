import BulkDiffuseMinor

noncomputable section
open Filter Finset MeasureTheory GoldbachMajorArc BulkCircle Set

namespace LiLiuBulkMass

def negativeMinorSet (N : ℕ) : Set ℝ :=
  Ioc 0 1 ∩ {t | (frozenMinorIntegrand N t).re < -(N:ℝ)/294912}

theorem frozenMinorIntegrand_measurable (N : ℕ) : Measurable (frozenMinorIntegrand N) := by
  let x := 9*N/10
  let A := GoldbachBlockGeometry.arcs (cut x) (length x)
  have hA : MeasurableSet A := GoldbachEstermann.measurable_block_arcs _ _
  have hc : Continuous (integrand (start x (N+1)) (length x) N) := by unfold integrand S primeSum phase; fun_prop
  exact hc.measurable.indicator hA.compl

theorem negativeMinorSet_measurable (N : ℕ) : MeasurableSet (negativeMinorSet N) :=
  measurableSet_Ioc.inter (measurableSet_lt (Complex.continuous_re.measurable.comp (frozenMinorIntegrand_measurable N))
    measurable_const)

theorem eventually_negative_minor_measure :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      (Real.log N)^62 < (147456*(2:ℝ)^126*N)*volume.real (negativeMinorSet N) := by
  filter_upwards [eventually_minor_spread,eventually_ge_atTop (2:ℕ)] with N h hN
  intro hf
  by_contra! hsmall
  let U := Ioc (0:ℝ) 1
  let E := negativeMinorSet N
  let V := U \ E
  let F := frozenMinorIntegrand N
  have hE := negativeMinorSet_measurable N
  have hv : MeasurableSet V := measurableSet_Ioc.diff hE
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := h hf E hE inter_subset_left hsmall
  change (∫ t in V,F t).re ≤ -(N:ℝ)/147456 at hs
  let x := 9*N/10
  have hcont : Continuous (integrand (start x (N+1)) (length x) N) := by unfold integrand S primeSum phase; fun_prop
  have hA := GoldbachEstermann.measurable_block_arcs (cut x) (length x)
  have hiU : IntegrableOn F U :=
    ((hcont.integrableOn_Icc (a:=0) (b:=1)).mono_set Ioc_subset_Icc_self).indicator hA.compl
  have hi := hiU.mono_set (sdiff_subset : V⊆U)
  have hfin : volume V ≠ ⊤ := ne_of_lt ((measure_mono (sdiff_subset : V⊆U)).trans_lt (by simp [U]))
  have hlo := setIntegral_mono_on (μ:=volume) (f:=fun _ : ℝ => -(N:ℝ)/294912)
    (g:=fun t => (F t).re) (integrableOn_const hfin) hi.re hv (by
      intro t ht
      exact le_of_not_gt (fun hh => ht.2 ⟨ht.1,hh⟩))
  have hreal : (∫ t in V,(F t).re)=(∫ t in V,F t).re := integral_re hi
  rw [setIntegral_const,smul_eq_mul,hreal] at hlo
  have hvol : volume.real V ≤ 1 := by
    apply (measureReal_mono (μ:=volume) (sdiff_subset : V⊆U) (by simp [U])).trans_eq
    simp [U,Measure.real,Real.volume_Ioc]
  linarith only [hs,hlo,mul_le_mul_of_nonneg_right hvol hn.le,hn]

end LiLiuBulkMass

#print axioms LiLiuBulkMass.eventually_negative_minor_measure

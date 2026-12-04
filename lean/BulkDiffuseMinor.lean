import BulkPointwiseMinor

noncomputable section
open Finset Filter MeasureTheory GoldbachMajorArc BulkCircle

namespace LiLiuBulkMass

def frozenMinorIntegrand (N : ℕ) (t : ℝ) : ℂ :=
  let x := 9*N/10
  (GoldbachBlockGeometry.arcs (cut x) (length x))ᶜ.indicator
    (integrand (start x (N+1)) (length x) N) t

/-- Even after deleting an arbitrary measurable set of additive frequencies,
the minor-arc obstruction persists with explicit cost per unit length. -/
theorem eventually_minor_after_deletion :
    ∀ᶠ N : ℕ in atTop, frozenSmall N → ∀ E : Set ℝ,
      MeasurableSet E → E ⊆ Set.Ioc 0 1 →
      (∫ t in Set.Ioc (0:ℝ) 1 \ E, frozenMinorIntegrand N t).re ≤
        -(N:ℝ)/73728+((2:ℝ)^63*N/(Real.log N)^31)^2*volume.real E := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp minor_window
  filter_upwards [pointwise_minor_obstruction,eventually_ge_atTop (10*(x₀+100))] with N hminor hn
  intro hf E hE hEU
  let x := 9*N/10
  let L := start x (N+1)
  let D := length x
  let U := Set.Ioc (0:ℝ) 1
  let A := GoldbachBlockGeometry.arcs (cut x) D
  let F := frozenMinorIntegrand N
  let B := (2:ℝ)^63*N/(Real.log N)^31
  have hx : x₀ ≤ x := by dsimp [x]; omega
  have hx2 : 2 ≤ x := by dsimp [x]; omega
  have hxN : x ≤ N := by dsimp [x]; omega
  have hNsq : N ≤ x^2 := by
    have htwo : N ≤ 2*x := by dsimp [x]; omega
    exact htwo.trans (by rw [sq]; exact Nat.mul_le_mul_right x hx2)
  have hlog : Real.log N ≤ 2*Real.log x := by
    have h := Real.log_le_log (by exact_mod_cast (show 0<N by omega) : 0 < (N:ℝ))
      (show (N:ℝ) ≤ (x:ℝ)^2 by exact_mod_cast hNsq)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hlx : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx2 : (1:ℝ)<x)
  have hln : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hB : (2:ℝ)^32*x/(Real.log x)^31 ≤ B := by
    dsimp only [B]
    apply (div_le_div_iff₀ (pow_pos hlx 31) (pow_pos hln 31)).mpr
    have hp := pow_le_pow_left₀ hln.le hlog 31
    rw [mul_pow] at hp
    calc
      _ ≤ (2:ℝ)^32*(N:ℝ)*(2^31*(Real.log x)^31) := by gcongr
      _ = _ := by ring
  have hg : x ≤ 4*L ∧ 0 < D ∧ D ≤ L ∧ L+D+1 ≤ x := by
    dsimp [L,D,start,length,x]; omega
  have hm := hx₀ x hx L D hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  have hA : MeasurableSet A := GoldbachEstermann.measurable_block_arcs _ _
  have hcont : Continuous (integrand L D N) := by unfold integrand S primeSum phase; fun_prop
  have hFI : IntegrableOn F U := by
    change Integrable (Aᶜ.indicator (integrand L D N)) (volume.restrict U)
    exact ((hcont.integrableOn_Icc (a:=0) (b:=1)).mono_set Set.Ioc_subset_Icc_self).indicator hA.compl
  have hpt (t : ℝ) (ht : t∈E) : ‖F t‖ ≤ B^2 := by
    change ‖Aᶜ.indicator (integrand L D N) t‖ ≤ _
    by_cases ha : t∈A
    · rw [Set.indicator_of_notMem (by simpa using ha : t∉Aᶜ),norm_zero]
      exact sq_nonneg _
    · rw [Set.indicator_of_mem ha]
      simp only [integrand,norm_mul,norm_pow,BulkCircle.norm_phase,mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hm t (Set.Ioc_subset_Icc_self (hEU ht)) ha).trans hB) 2
  have hfin : volume E < ⊤ := (measure_mono hEU).trans_lt (by simp)
  have hcost := norm_setIntegral_le_of_norm_le_const hfin hpt
  have hneg := hminor hf
  rw [minorCoefficient,intervalIntegral.integral_of_le zero_le_one] at hneg
  change (∫ t in U,F t).re ≤ -(N:ℝ)/73728 at hneg
  change (∫ t in U \ E,F t).re ≤ -(N:ℝ)/73728+B^2*volume.real E
  rw [setIntegral_sdiff hE hFI hEU,Complex.sub_re]
  linarith only [hneg,hcost,(abs_le.mp (Complex.abs_re_le_norm (∫ t in E,F t))).1]

/-- The signed obstruction for the actual modulus survives removing any set
of length at most log(N)^62 divided by an explicit constant times N. -/
theorem eventually_minor_spread :
    ∀ᶠ N : ℕ in atTop, frozenSmall N → ∀ E : Set ℝ,
      MeasurableSet E → E ⊆ Set.Ioc 0 1 →
      (147456*(2:ℝ)^126*N)*volume.real E ≤ (Real.log N)^62 →
      (∫ t in Set.Ioc (0:ℝ) 1 \ E, frozenMinorIntegrand N t).re ≤ -(N:ℝ)/147456 := by
  filter_upwards [eventually_minor_after_deletion,eventually_ge_atTop (2:ℕ)] with N hh hN
  intro h E hE hsub hm
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN : (1:ℝ)<N)
  have hNN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hbd : ((2:ℝ)^63*N/(Real.log N)^31)^2*volume.real E ≤ (N:ℝ)/147456 := by
    rw [div_pow,div_mul_eq_mul_div,←pow_mul]
    apply (div_le_div_iff₀ (pow_pos hL _) (by norm_num)).mpr
    calc
      _ = (N:ℝ)*((147456*(2:ℝ)^126*N)*volume.real E) := by ring
      _ ≤ (N:ℝ)*(Real.log N)^62 := mul_le_mul_of_nonneg_left hm hNN
      _ = _ := by norm_num
  linarith only [hh h E hE hsub,hbd]

end LiLiuBulkMass

#print axioms LiLiuBulkMass.eventually_minor_after_deletion
#print axioms LiLiuBulkMass.eventually_minor_spread

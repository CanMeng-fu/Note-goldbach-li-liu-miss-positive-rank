import BulkMinorPolynomial
import BulkOddPrimeFrequencies

noncomputable section
open Finset Filter MeasureTheory GoldbachMajorArc BulkCircle
namespace LiLiuBulkMass

/-- The full-circle convolution coefficient is nonnegative for the actual
prime weights. Thus deleting the major arcs can change the sign of the form. -/
theorem full_prime_coefficient_nonneg (s D n : ℕ) :
    0 ≤ (∫ t in (0:ℝ)..1, integrand s D n t).re := by
  let X := s+D+1
  simp only [integrand,as_mask X s D (le_refl X),coefficient_formula,Complex.ofReal_re]
  apply sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split_ifs
  · apply mul_nonneg <;> unfold ww <;> split <;> first | exact pw_nonneg _ | rfl
  · rfl

theorem eventually_major_compensation :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let x := 9*N/10
      let s := start x (N+1)
      let D := length x
      (N:ℝ)/73728 ≤ (GoldbachBlockGeometry.majorContribution (cut x) D (integrand s D N)).re ∧
      0 ≤ (∫ t in (0:ℝ)..1, integrand s D N t).re := by
  filter_upwards [pointwise_minor_obstruction] with N h
  intro hf x s D
  have hc : Continuous (integrand s D N) := by unfold integrand S primeSum phase; fun_prop
  have split := congrArg Complex.re (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (GoldbachEstermann.measurable_block_arcs (cut x) D) (hc.intervalIntegrable 0 1))
  rw [Complex.add_re] at split
  have minor := h hf
  change (GoldbachBlockGeometry.majorContribution (cut x) D (integrand s D N)).re+
    (minorCoefficient x (N+1) N).re=(∫ t in (0:ℝ)..1,integrand s D N t).re at split
  change (minorCoefficient x (N+1) N).re≤ -(N:ℝ)/73728 at minor
  exact ⟨by linarith only [minor,split,full_prime_coefficient_nonneg s D N],full_prime_coefficient_nonneg s D N⟩

/-- The odd central prime sine transform has a lower bound on every direction
of one k-dimensional space, even when integrated with the minor-arc mask. -/
theorem eventually_minor_odd_energy :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let x := 9*N/10
      let A := GoldbachBlockGeometry.arcs (cut x) (length x)
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let k := max 1 ⌊(Real.log N)^2⌋₊
      ∃ d : ℕ, 0<d ∧ k*d≤H ∧ ∀ z : Fin k→ℂ,
        ((N:ℝ)/147456)*(∑ i,‖z i‖^2) ≤ ∫ t in (0:ℝ)..1,
        Aᶜ.indicator (fun u => (centralPrimeSine N u)^2*‖progressionPolynomial d z u‖^2) t := by
  filter_upwards [eventually_minor_polynomial_floor,eventually_ge_atTop (100:ℕ)] with N h hn
  intro hf x A H k
  obtain ⟨d,dp,cap,hz⟩ := h hf
  refine ⟨d,dp,cap,?_⟩
  intro z
  let s := start x (N+1)
  let D := length x
  let P := progressionPolynomial d z
  let G (t : ℝ) := integrand s D N t*(‖P t‖^2:ℝ)
  let B (t : ℝ) := (centralPrimeSine N t)^2*‖P t‖^2
  have cP : Continuous P := by unfold P progressionPolynomial phase; fun_prop
  have cG : Continuous G := by unfold G integrand S primeSum phase; fun_prop
  have cB : Continuous B := by unfold B centralPrimeSine; fun_prop
  have hA : MeasurableSet Aᶜ := (GoldbachEstermann.measurable_block_arcs _ _).compl
  have hG : IntervalIntegrable (Aᶜ.indicator G) volume 0 1 :=
    ⟨(cG.intervalIntegrable ..).1.indicator hA,(cG.intervalIntegrable ..).2.indicator hA⟩
  have hB : IntervalIntegrable (Aᶜ.indicator B) volume 0 1 :=
    ⟨(cB.intervalIntegrable ..).1.indicator hA,(cB.intervalIntegrable ..).2.indicator hA⟩
  have hm (t : ℝ) : frozenMinorIntegrand N t*(‖P t‖^2:ℝ)=Aᶜ.indicator G t := by
    by_cases ha : t∈Aᶜ <;> change Aᶜ.indicator (integrand s D N) t * _ = _
    · simp [ha,G]
    · simp [ha]
  have comp (t : ℝ) : -(Aᶜ.indicator G t).re ≤ Aᶜ.indicator B t := by
    by_cases ha : t∈Aᶜ
    · simp only [Set.indicator_of_mem ha,G,B,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      let W := S s D t*phase (-(N:ℝ)/2*t)
      have hw : W^2=integrand s D N t := by
        simp only [W,integrand,mul_pow]
        congr 1
        rw [sq,←BulkCircle.phase_add]
        congr 1
        ring
      have im : W.im=centralPrimeSine N t := central_sine_im hn t
      rw [←hw,pow_two,Complex.mul_re,←im]
      nlinarith only [mul_nonneg (sq_nonneg W.re) (sq_nonneg ‖P t‖)]
    · simp [Set.indicator_of_notMem ha]
  have floor := hz z
  change _ ≤ -(∫ t in (0:ℝ)..1,frozenMinorIntegrand N t*(‖P t‖^2:ℝ)).re at floor
  simp_rw [hm] at floor
  have re : (∫ t in (0:ℝ)..1,(Aᶜ.indicator G t).re)=(∫ t in (0:ℝ)..1,Aᶜ.indicator G t).re :=
    intervalIntegral.intervalIntegral_re (𝕜:=ℂ) hG
  rw [←re,←intervalIntegral.integral_neg] at floor
  have ir : IntervalIntegrable (fun t => (Aᶜ.indicator G t).re) volume 0 1 := ⟨hG.1.re,hG.2.re⟩
  exact floor.trans (intervalIntegral.integral_mono_on zero_le_one ir.neg hB (fun t _ => comp t))

end LiLiuBulkMass
#print axioms LiLiuBulkMass.full_prime_coefficient_nonneg
#print axioms LiLiuBulkMass.eventually_major_compensation
#print axioms LiLiuBulkMass.eventually_minor_odd_energy

import BulkMinorCoercivity
import BulkOddTranslate
import BulkDiffuseMinor

noncomputable section
open Filter Finset MeasureTheory GoldbachMajorArc BulkCircle
open scoped ComplexConjugate
namespace LiLiuBulkMass

def progressionPolynomial {k : ℕ} (d : ℕ) (z : Fin k → ℂ) (t : ℝ) :=
  ∑ i, z i * phase (2*(i.val:ℝ)*d*t)

/-- The matrix form is exactly a minor-arc integral for the original central
prime sample, including its complex phase and its actual fixed arc mask. -/
theorem minorForm_as_integral {N d k : ℕ} (cap : 2*(k*d)≤N) (z : Fin k → ℂ) :
    minorForm N d z = -(∫ t in (0:ℝ)..1,
      frozenMinorIntegrand N t * (‖progressionPolynomial d z t‖^2:ℝ)).re := by
  let x := 9*N/10
  let D := length x
  let s := start x (N+1)
  let A := GoldbachBlockGeometry.arcs (cut x) D
  let F (n : ℕ) := Aᶜ.indicator (integrand s D n)
  let u (i : Fin k) (t : ℝ) := phase (2*(i.val:ℝ)*d*t)
  have hA := GoldbachEstermann.measurable_block_arcs (cut x) D
  have hi (n : ℕ) : IntervalIntegrable (F n) volume 0 1 := by
    have hc : Continuous (integrand s D n) := by unfold integrand S primeSum phase; fun_prop
    exact ⟨(hc.intervalIntegrable 0 1).1.indicator hA.compl,(hc.intervalIntegrable 0 1).2.indicator hA.compl⟩
  have arg (i j : Fin k) : (minorIndex N d i j:ℝ) = (N:ℝ)+2*((j.val:ℝ)-(i.val:ℝ))*d := by
    have ij : 2*((i.val-j.val)*d)≤N :=
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d (by have := i.isLt; omega : i.val-j.val≤k))).trans cap
    by_cases h : i.val≤j.val
    · rw [minorIndex,ite_eq_left h]; push_cast [Nat.cast_sub h]; ring
    · have hji : j.val ≤ i.val := by omega
      rw [minorIndex,ite_eq_right h,Nat.cast_sub ij]
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hji]
      ring
  have shift (i j : Fin k) (t : ℝ) : F N t*(u i t*conj (u j t))=F (minorIndex N d i j) t := by
    by_cases h : t∈Aᶜ
    · simp only [F,Set.indicator_of_mem h,integrand]
      have sub : u i t*conj (u j t)=phase (2*(i.val:ℝ)*d*t-2*(j.val:ℝ)*d*t) :=
        (OAI.Problem337.HyperbolaCorrelation.phase_sub _ _).symm
      rw [sub,mul_assoc,←BulkCircle.phase_add,arg]
      congr 2
      ring
    · simp [F,Set.indicator_of_notMem h]
  let term (i j : Fin k) (t : ℝ) := (z i*conj (z j))*F (minorIndex N d i j) t
  have ht (i j : Fin k) : IntervalIntegrable (term i j) volume 0 1 := (hi _).const_mul _
  have point (t : ℝ) : frozenMinorIntegrand N t*(‖progressionPolynomial d z t‖^2:ℝ) =
      ∑ i,∑ j,term i j t := by
    change F N t * ↑(‖∑ i,z i*u i t‖^2) = _
    rw [Complex.ofReal_pow,←Complex.mul_conj',map_sum,sum_mul]
    simp only [mul_sum,map_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [term]
    rw [←shift i j t]
    ring
  have hirow (i : Fin k) : IntervalIntegrable (fun t => ∑ j,term i j t) volume 0 1 := by
    convert IntervalIntegrable.sum univ (fun j _ => ht i j) using 1
    funext t
    simp only [Finset.sum_apply]
  rw [minorForm]
  simp_rw [point]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hirow i)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => ht _ j),term,intervalIntegral.integral_const_mul]
  simp only [Complex.re_sum]
  rfl

theorem eventually_minor_polynomial_floor :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let k := max 1 ⌊(Real.log N)^2⌋₊
      ∃ d : ℕ, 0<d ∧ k*d≤H ∧ ∀ z : Fin k→ℂ,
        ((N:ℝ)/147456)*(∑ i,‖z i‖^2) ≤ -(∫ t in (0:ℝ)..1,
          frozenMinorIntegrand N t * (‖progressionPolynomial d z t‖^2:ℝ)).re := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_minor_form_floor,eventually_ge_atTop (100:ℕ),
    hl.eventually_ge_atTop 2] with N h hn hL
  intro hf H k
  obtain ⟨d,p,cap,hz⟩ := h hf
  change k*d≤H at cap
  have hw := width_bound hn hL
  change 100*H≤N at hw
  exact ⟨d,p,cap,fun z => (hz z).trans_eq (minorForm_as_integral (by omega) z)⟩

end LiLiuBulkMass
#print axioms LiLiuBulkMass.minorForm_as_integral
#print axioms LiLiuBulkMass.eventually_minor_polynomial_floor

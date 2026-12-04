import BulkManyNegativeFrequencies

noncomputable section
open Filter Finset MeasureTheory GoldbachMajorArc BulkCircle Set
open scoped Classical

namespace LiLiuBulkMass

/-- The sine transform in the physical coordinate centered at N/2, with the
actual log-prime weight used in the central block. -/
def centralPrimeSine (N : ℕ) (t : ℝ) : ℝ :=
  let x := 9*N/10
  let L := start x (N+1)
  let D := length x
  ∑ n∈range (N+1),ww L D n*Real.sin (2*Real.pi*(((n:ℝ)-N/2)*t))

theorem central_sine_im {N : ℕ} (hN : 100 ≤ N) (t : ℝ) :
    let x := 9*N/10
    let W := S (start x (N+1)) (length x) t * phase (-(N:ℝ)/2*t)
    W.im=centralPrimeSine N t := by
  intro x W
  let L := start x (N+1)
  let D := length x
  have hLD : L+D+1 ≤ N := by dsimp [L,D,start,length,x]; omega
  change (S L D t*phase (-(N:ℝ)/2*t)).im = _
  rw [as_mask N L D hLD,sum_mul,Complex.im_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_assoc,←BulkCircle.phase_add]
  have heq : (n:ℝ)*t+ -(N:ℝ)/2*t=((n:ℝ)-N/2)*t := by ring
  simp only [heq,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,phase,Complex.exp_ofReal_mul_I_im]
  rfl

theorem central_sine_large {N : ℕ} (hN : 100 ≤ N) {t : ℝ} (ht : t∈negativeMinorSet N) :
    (N:ℝ)/294912 < (centralPrimeSine N t)^2 := by
  let x := 9*N/10
  let L := start x (N+1)
  let D := length x
  let A := GoldbachBlockGeometry.arcs (cut x) D
  let W := S L D t*phase (-(N:ℝ)/2*t)
  have h := ht.2
  change (Aᶜ.indicator (integrand L D N) t).re < -(N:ℝ)/294912 at h
  have ha : t∈Aᶜ := by
    by_contra hn
    rw [Set.indicator_of_notMem hn,Complex.zero_re] at h
    linarith only [h,Nat.cast_nonneg (α:=ℝ) N]
  rw [Set.indicator_of_mem ha] at h
  have hw : W^2=integrand L D N t := by
    simp only [W,integrand,mul_pow]
    congr 1
    rw [sq,←BulkCircle.phase_add]
    congr 1
    ring
  rw [←hw,pow_two,Complex.mul_re] at h
  have him : W.im=centralPrimeSine N t := central_sine_im hN t
  rw [←him]
  nlinarith only [h,sq_nonneg W.re]

theorem eventually_many_odd_prime_frequencies :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      ∃ v∈Icc (0:ℝ) 1, max 1 ⌊(Real.log N)^2⌋₊ ≤
        ((range N).filter (fun j : ℕ => (N:ℝ)/294912 <
          (centralPrimeSine N (((j:ℝ)+v)/N))^2)).card := by
  filter_upwards [eventually_many_negative_frequencies,eventually_ge_atTop (100:ℕ)] with N h hn
  intro hf
  obtain ⟨v,hv,hJ⟩ := h hf
  refine ⟨v,hv,hJ.trans (card_le_card ?_)⟩
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,central_sine_large hn (mem_filter.mp hj).2⟩

end LiLiuBulkMass

#print axioms LiLiuBulkMass.central_sine_large
#print axioms LiLiuBulkMass.eventually_many_odd_prime_frequencies

import RemoteCrossedSemiprimes

noncomputable section
open Finset MeasureTheory OAI.Ostmann
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped SchwartzMap

namespace LiLiuRemoteSelberg

private theorem window_norm_product_integrable (W : 𝓢(ℝ,ℂ)) (ξ ζ : ℝ) {T : ℝ} (hT : 0<T) :
    Integrable (fun x : ℝ => ‖W ((x-ξ)/(1/T))‖*‖W ((x-ζ)/(1/T))‖) := by
  let F (s : ℝ) := V5v W (1/T) (one_div_pos.mpr hT) (fun _ : Unit => (1:ℂ)) (fun _ => s)
  have happ (s x : ℝ) : F s x = W ((x-s)/(1/T)) := by simp [F,Vjh]
  have hh := ((F ξ).memLp 2).norm.integrable_mul ((F ζ).memLp 2).norm
  change Integrable (fun x : ℝ => ‖F ξ x‖*‖F ζ x‖) at hh
  simpa only [happ] using hh

theorem crossed_part_integrable (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L : ℝ) {T : ℝ}
    (hT : 0<T) (negative : Bool) : Integrable (fun x => crossedPart W m N M X c L T x negative) := by
  have ht (z : PrimeQuad N M) : Integrable (fun x => semiprimeTupleWeight W m N M X c L T x z) := by
    rcases z with ⟨p,q,u,v⟩
    by_cases h : p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v)
    · let A := |(residueSign N p.val q.val).re| * |(residueSign N u.val v.val).re| *
        (zeroHeightEdgeAmplitude X (c/L) p.val q.val * zeroHeightEdgeAmplitude X (c/L) u.val v.val) *
        gridFrequencyWeight m c L (Real.log u.val-Real.log p.val) *
        gridFrequencyWeight m c L (Real.log q.val-Real.log v.val)
      have hh := (window_norm_product_integrable W (ratioFrequency p.val q.val) (ratioFrequency u.val v.val) hT).const_mul A
      apply hh.congr
      filter_upwards with x
      simp only [A,semiprimeTupleWeight,primeWindowPairWeight,ite_eq_left h]
      ring
    · simpa only [semiprimeTupleWeight,ite_eq_right h,Pi.zero_def] using integrable_zero ℝ ℝ volume
  have hm (h : ℕ×ℕ) : Integrable (fun x => crossedMass W m N M X c L T x h) := by
    apply integrable_finsetSum _ fun z _ => ?_
    by_cases he : crossedProducts z=h
    · simpa only [ite_eq_left he] using ht z
    · simpa only [ite_eq_right he,Pi.zero_def] using integrable_zero ℝ ℝ volume
  apply integrable_finsetSum _ fun h _ => ?_
  exact (hm h).const_mul _

theorem integral_crossed_difference (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L : ℝ) {T : ℝ} (hT : 0<T) :
    (∫ x, crossedPart W m N M X c L T x false - crossedPart W m N M X c L T x true) =
      (∫ x, crossedPart W m N M X c L T x false) - ∫ x, crossedPart W m N M X c L T x true :=
  integral_sub (crossed_part_integrable W m N M X c L hT false) (crossed_part_integrable W m N M X c L hT true)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.crossed_part_integrable
#print axioms LiLiuRemoteSelberg.integral_crossed_difference

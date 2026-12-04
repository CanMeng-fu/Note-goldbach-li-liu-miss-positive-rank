import Mathlib

open Filter MeasureTheory Polynomial ContinuousMap
open scoped Topology

namespace LiLiuRemoteMoments

abbrev Interval := Set.Icc (0 : ℝ) 1

private theorem poly_integrable (p : Polynomial ℝ) (μ : Measure Interval) [IsFiniteMeasure μ] :
    Integrable (fun x : Interval => p.eval (x : ℝ)) μ :=
  (BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn _)).integrable μ

private theorem polynomial_moment_limit {ι : Type*} {l : Filter ι}
    (μs : ι → Measure Interval) (μ : Measure Interval)
    [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (hm : ∀ m : ℕ, Tendsto (fun i => ∫ x : Interval, (x : ℝ)^m ∂μs i) l
      (𝓝 (∫ x : Interval, (x : ℝ)^m ∂μ))) (p : Polynomial ℝ) :
    Tendsto (fun i => ∫ x : Interval, p.eval (x : ℝ) ∂μs i) l
      (𝓝 (∫ x : Interval, p.eval (x : ℝ) ∂μ)) := by
  induction p using Polynomial.induction_on' with
  | monomial m a => simpa [Polynomial.eval_monomial, integral_const_mul] using (hm m).const_mul a
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, integral_add (poly_integrable p _) (poly_integrable q _)]
      using hp.add hq

private theorem integral_approx (μ : Measure Interval) [IsFiniteMeasure μ] (f : C(Interval, ℝ))
    (p : Polynomial ℝ) {δ : ℝ} (hδ : 0 < δ) (h : ‖p.toContinuousMapOn _ - f‖ < δ) :
    dist (∫ x, p.eval (x : ℝ) ∂μ) (∫ x, f x ∂μ) ≤ δ * μ.real Set.univ := by
  have hf : Integrable (fun x : Interval => f x) μ := (BoundedContinuousFunction.mkOfCompact f).integrable μ
  rw [dist_eq_norm, ← integral_sub (poly_integrable p μ) hf]
  apply norm_integral_le_of_norm_le_const (Eventually.of_forall (fun x => ?_))
  exact ((ContinuousMap.norm_lt_iff _ hδ).mp h x).le

/-- On the unit interval, convergence of all power moments, including the mass at degree zero,
implies convergence against every real continuous function. -/
theorem integral_tendsto_of_moments {ι : Type*} {l : Filter ι}
    (μs : ι → Measure Interval) (μ : Measure Interval)
    [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (hm : ∀ m : ℕ, Tendsto (fun i => ∫ x : Interval, (x : ℝ)^m ∂μs i) l
      (𝓝 (∫ x : Interval, (x : ℝ)^m ∂μ))) (f : C(Interval, ℝ)) :
    Tendsto (fun i => ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by
  have hmass : Tendsto (fun i => (μs i).real Set.univ) l (𝓝 (μ.real Set.univ)) := by
    simpa [integral_const] using hm 0
  let B := μ.real Set.univ + 1
  have hμ : μ.real Set.univ < B := lt_add_one _
  have hB : 0 < B := (measureReal_nonneg : 0 ≤ μ.real Set.univ).trans_lt hμ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (3*B)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f δ hδ
  have hpol := polynomial_moment_limit μs μ hm p
  filter_upwards [hmass.eventually_lt_const hμ, Metric.tendsto_nhds.mp hpol (ε/3) (by positivity)]
    with i hi hclose
  have h₁ := (integral_approx (μs i) f p hδ hp).trans (mul_le_mul_of_nonneg_left hi.le hδ.le)
  have h₂ := (integral_approx μ f p hδ hp).trans (mul_le_mul_of_nonneg_left hμ.le hδ.le)
  have hδB : δ * B = ε/3 := by dsimp [δ]; field_simp [hB.ne']
  apply (dist_triangle4 _ (∫ x : Interval, p.eval (x : ℝ) ∂μs i) (∫ x : Interval, p.eval (x : ℝ) ∂μ) _).trans_lt
  rw [dist_comm] at h₁
  linarith

theorem finiteMeasure_tendsto_of_moments {ι : Type*} {l : Filter ι}
    (μs : ι → FiniteMeasure Interval) (μ : FiniteMeasure Interval)
    (hm : ∀ m : ℕ, Tendsto (fun i => ∫ x : Interval, (x : ℝ)^m ∂(μs i : Measure Interval)) l
      (𝓝 (∫ x : Interval, (x : ℝ)^m ∂(μ : Measure Interval)))) :
    Tendsto μs l (𝓝 μ) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f =>
    integral_tendsto_of_moments (fun i => ↑(μs i)) (↑μ) hm f.toContinuousMap

end LiLiuRemoteMoments

#print axioms LiLiuRemoteMoments.integral_tendsto_of_moments
#print axioms LiLiuRemoteMoments.finiteMeasure_tendsto_of_moments

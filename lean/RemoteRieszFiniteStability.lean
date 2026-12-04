import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Filter
open scoped Topology ComplexConjugate

namespace LiLiuRemoteRiesz

noncomputable def combinedCoefficients {k m : ℕ} (w : Fin k → Fin m → ℂ) (x : Fin k → ℂ)
    (j : Fin m) : ℂ := ∑ i, x i * w i j

noncomputable def kernelQuadratic {k m : ℕ} (A : Fin m → Fin m → ℂ)
    (w : Fin k → Fin m → ℂ) (x : Fin k → ℂ) : ℝ :=
  (∑ i, ∑ j, conj (combinedCoefficients w x i) * combinedCoefficients w x j * A i j).re

private theorem compact_margin {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
    (S : Set E) (hS : IsCompact S) (Q : P → E → ℝ)
    (hQ : Continuous (fun q : P × E => Q q.1 q.2)) (p : P) (pn : ℕ → P)
    (hp : ∀ x ∈ S, 0 < Q p x) (hn : Tendsto pn atTop (𝓝 p)) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, η < Q (pn n) x := by
  let U : Set ((P × ℝ) × E) := {q | q.1.2 < Q q.1.1 q.2}
  have ho : IsOpen U := isOpen_lt (continuous_snd.comp continuous_fst)
    (hQ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hsub : ({(p,0)} : Set (P × ℝ)) ×ˢ S ⊆ U := by
    rintro ⟨v,x⟩ ⟨hv,hx⟩
    exact (show v = (p,0) from hv) ▸ hp x hx
  obtain ⟨W,V,hW,_,hpW,hSV,hWV⟩ := generalized_tube_lemma isCompact_singleton hS ho hsub
  have h₀ : (p,0) ∈ W := hpW (mem_singleton _)
  have ht : Continuous (fun t : ℝ => (p,t)) := continuous_const.prodMk continuous_id
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hW.preimage ht) 0 h₀
  have hη : (p,ε/2) ∈ W := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hpn : Tendsto (fun n => (pn n, ε/2)) atTop (𝓝 (p,ε/2)) := hn.prodMk_nhds tendsto_const_nhds
  refine ⟨ε/2, half_pos hε, ?_⟩
  filter_upwards [hpn.eventually (hW.mem_nhds hη)] with n h
  intro x hx
  exact hWV (show ((pn n, ε/2), x) ∈ W ×ˢ V from ⟨h,hSV hx⟩)

private theorem kernel_continuous {k m : ℕ} (w : Fin k → Fin m → ℂ) :
    Continuous (fun p : (Fin m → Fin m → ℂ) × (Fin k → ℂ) => kernelQuadratic p.1 w p.2) := by
  unfold kernelQuadratic combinedCoefficients
  fun_prop

/-- Stability for the finite product norm used in the finite kernel testing condition. -/
theorem finite_kernel_stability {k m : ℕ} (A : Fin m → Fin m → ℂ)
    (An : ℕ → Fin m → Fin m → ℂ) (w : Fin k → Fin m → ℂ)
    (hp : ∀ x : Fin k → ℂ, ‖x‖ = 1 → 0 < kernelQuadratic A w x)
    (hn : ∀ i j, Tendsto (fun n => An n i j) atTop (𝓝 (A i j))) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ x : Fin k → ℂ, ‖x‖ = 1 → η < kernelQuadratic (An n) w x := by
  have hAn := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hn i)
  simpa [Metric.mem_sphere,dist_zero_right] using
    compact_margin (Metric.sphere (0 : Fin k → ℂ) 1) (isCompact_sphere _ _)
      (fun M x => kernelQuadratic M w x) (kernel_continuous w) A An
      (fun x hx => hp x (by simpa [Metric.mem_sphere,dist_zero_right] using hx)) hAn

/-- The same stability statement for the Euclidean coefficient norm. -/
theorem finite_kernel_stability_euclidean {k m : ℕ} (A : Fin m → Fin m → ℂ)
    (An : ℕ → Fin m → Fin m → ℂ) (w : Fin k → Fin m → ℂ)
    (hp : ∀ x : EuclideanSpace ℂ (Fin k), ‖x‖ = 1 → 0 < kernelQuadratic A w (fun i => x i))
    (hn : ∀ i j, Tendsto (fun n => An n i j) atTop (𝓝 (A i j))) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ x : EuclideanSpace ℂ (Fin k),
      ‖x‖ = 1 → η < kernelQuadratic (An n) w (fun i => x i) := by
  have hAn := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hn i)
  have hQ : Continuous (fun p : (Fin m → Fin m → ℂ) × EuclideanSpace ℂ (Fin k) =>
      kernelQuadratic p.1 w (fun i => p.2 i)) := by
    unfold kernelQuadratic combinedCoefficients
    fun_prop
  simpa [Metric.mem_sphere,dist_zero_right] using
    compact_margin (Metric.sphere (0 : EuclideanSpace ℂ (Fin k)) 1) (isCompact_sphere _ _)
      (fun M x => kernelQuadratic M w (fun i => x i)) hQ A An
      (fun x hx => hp x (by simpa [Metric.mem_sphere,dist_zero_right] using hx)) hAn

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.finite_kernel_stability
#print axioms LiLiuRemoteRiesz.finite_kernel_stability_euclidean

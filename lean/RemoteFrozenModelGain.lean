import RemoteNegativeModelGram
import RemoteModelEulerScale
import RemoteModelDiagonalMap

noncomputable section
open ConditionalGoldbach Complex Filter Finset
open scoped ComplexConjugate ComplexOrder Topology

namespace LiLiuRemoteSelberg

def modelGain (c : ℝ) := (1/(4*c))*(Real.exp (-2)/(2*c))*(Real.exp (-c)/4)^2

theorem modelGain_pos {c : ℝ} (hc : 0<c) : 0 < modelGain c := by
  unfold modelGain
  positivity

/-- The complete continued model in the platform kernel contributes a
uniformly positive quadratic form after its prescribed minus sign. -/
theorem eventually_negativeContinuedModel_lower {c θ : ℝ} (hc : 0<c) (hθ : 0<θ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ r : ℕ, (r:ℝ) ≤ 2*(Real.log N)^2 →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, let s := fun i : Fin r => gridPoint c (Real.log N) i
          modelGain c*(Real.log N)^2*‖z‖^2 ≤
            (∑ i, ∑ j, z i*conj (z j)*(-continuedModel N (s i) (conj (s j)))).re := by
  filter_upwards [eventually_negativeModelGram_lower hc hθ,eventually_model_euler_scale hc,
    eventually_gridMultiplier_lower hc,eventually_ge_atTop (2:ℕ)] with N hgram heuler hmul hn
  intro he r hr
  let L := Real.log (N:ℝ)
  let s := fun i : Fin r => gridPoint c L i
  let B := modelEulerGram N s
  let a := Real.exp (-2)/(2*c)
  let d := Real.exp (-c)/4
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hs (i : Fin r) : (s i).re = c/L := by simp [s,gridPoint,line]
  obtain ⟨b,hb,heq,hscale⟩ := heuler he
  have hdiag (i : Fin r) : B i i = (b:ℂ) := by
    rw [show B i i = _ from modelEulerGram_diag N s hs i]
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using heq
  obtain ⟨U,hcod,hU⟩ := hgram r hr B (modelEulerGram_posSemidef N s
    (fun i => (hs i).symm ▸ div_pos hc hL)) hb hdiag
  refine ⟨U.comap (gridDiagonalMap N c),?_,?_⟩
  · exact (Nat.cast_le.mpr (gridDiagonalMap_codim_le N c U)).trans hcod
  · intro z hz
    let x := gridDiagonalMap N c z
    have hx : d^2*‖z‖^2 ≤ ‖x‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_le_sum fun j _ => ?_
      change d^2*‖z j‖^2 ≤ ‖gridMultiplier N c j*z j‖^2
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (hmul r hr j) 2) (sq_nonneg _)
    have hσ := singularSeries_pos N
    have h1 := mul_le_mul_of_nonneg_left (hU x hz) hσ.le
    dsimp only
    rw [gridModel_diagonal_form (by omega : 0<N) c z]
    apply le_trans _ h1
    change modelGain c*L^2*‖z‖^2 ≤ singularSeries N*(b*a*L*‖x‖^2)
    have h2 := mul_le_mul hscale hx (mul_nonneg (sq_nonneg d) (sq_nonneg ‖z‖)) (mul_pos hσ hb).le
    change L/(4*c)*(d^2*‖z‖^2) ≤ singularSeries N*b*‖x‖^2 at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos ha hL).le
    change 1/(4*c)*a*d^2*L^2*‖z‖^2 ≤ _
    convert h3 using 1 <;> ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_negativeContinuedModel_lower

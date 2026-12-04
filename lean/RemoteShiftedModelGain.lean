import RemoteModelLineMap
import RemoteFrozenModelGain
import RemoteFrozenRegularGrid

noncomputable section
open ConditionalGoldbach Complex Filter Finset LiLiuPositiveRank LiLiuKernelIndex
open scoped ComplexConjugate Topology

namespace LiLiuRemoteSelberg

def shiftPoint (c L v : ℝ) (j : ℕ) := line (c/L) (gridHeight c L j+v)

theorem shiftPoint_eq (c L v : ℝ) (j : ℕ) :
    shiftPoint c L v j=gridPoint c L j+(v:ℂ)*I := by
  unfold shiftPoint gridPoint line
  push_cast
  ring

theorem shift_height_bound {c L K v : ℝ} {r : ℕ} (hc : 0<c) (hL : 0<L)
    (hr : (r:ℝ)≤2*L^2) (hv : |v|≤K*L) (j : Fin r) :
    |gridHeight c L j+v| ≤ (4*Real.pi*c+K)*L := by
  linarith only [abs_add_le (gridHeight c L j) v,gridHeight_le hc hL hr j,hv]

def shiftedEmbedding (r : ℕ) {N : ℕ} {c : ℝ} (hc : 1<c) (hL : 8*c<Real.log N)
    (v : ℝ) : Fin r ↪ Point N where
  toFun j := ⟨shiftPoint c (Real.log N) v j, by
    have h := (regularEmbedding r hc hL j).property
    change 1/Real.log N < (gridPoint c (Real.log N) j).re ∧ (gridPoint c (Real.log N) j).re < 1/8 at h
    change 1/Real.log N < _ ∧ _ < 1/8
    simpa only [shiftPoint_eq,add_re,mul_I_re,ofReal_im,neg_zero,add_zero] using h⟩
  inj' := by
    intro i j hij
    have h := congrArg Subtype.val hij
    change shiftPoint c (Real.log N) v i=shiftPoint c (Real.log N) v j at h
    rw [shiftPoint_eq,shiftPoint_eq] at h
    exact (regularEmbedding r hc hL).injective (Subtype.ext (add_right_cancel h))

/-- A common translation preserves the pole and Euler Gram exactly. The
gamma multiplier is controlled uniformly throughout each fixed height range. -/
theorem eventually_shifted_model_lower {c K θ : ℝ} (hc : 0<c) (hK : 0≤K) (hθ : 0<θ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ r : ℕ, (r:ℝ)≤2*(Real.log N)^2 →
      ∀ v : ℝ, |v|≤K*Real.log N →
      let s := fun i : Fin r => shiftPoint c (Real.log N) v i
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
          ∀ z ∈ W, modelGain c*(Real.log N)^2*‖z‖^2 ≤
            (∑ i, ∑ j, z i*conj (z j)*(-continuedModel N (s i) (conj (s j)))).re := by
  filter_upwards [eventually_negativeModelGram_lower hc hθ,eventually_model_euler_scale hc,
    eventually_lineMultiplier_lower hc (K:=4*Real.pi*c+K) (by positivity),
    eventually_ge_atTop (2:ℕ)] with N hgram heuler hmul hn
  intro he r hr v hv s
  let L := Real.log (N:ℝ)
  let p := fun j : Fin r => gridPoint c L j
  let B := modelEulerGram N p
  let a := Real.exp (-2)/(2*c)
  let d := Real.exp (-c)/4
  have ha : 0<a := by dsimp [a]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hp (i : Fin r) : (p i).re=c/L := by simp [p,gridPoint,line]
  have ht (i j : Fin r) : s i + conj (s j) = p i + conj (p j) := by
    dsimp only [s,p,L]
    simp only [shiftPoint_eq,map_add,map_mul,conj_ofReal,conj_I]
    ring
  obtain ⟨b,hb,heq,hscale⟩ := heuler he
  have hdiag (i : Fin r) : B i i = (b:ℂ) := by
    rw [show B i i = _ from modelEulerGram_diag N p hp i]
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using heq
  obtain ⟨U,hcod,hU⟩ := hgram r hr B (modelEulerGram_posSemidef N p
    (fun i => (hp i).symm ▸ div_pos hc hL)) hb hdiag
  refine ⟨U.comap (lineDiagonalMap N s),?_,?_⟩
  · exact (Nat.cast_le.mpr (lineDiagonalMap_codim_le N s U)).trans hcod
  · intro z hz
    let x := lineDiagonalMap N s z
    have hx : d^2*‖z‖^2 ≤ ‖x‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
      apply sum_le_sum fun j _ => ?_
      change d^2*‖z j‖^2 ≤ ‖lineMultiplier N (s j)*z j‖^2
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le
        (hmul _ (shift_height_bound hc hL hr hv j)) 2) (sq_nonneg _)
    have hσ := singularSeries_pos N
    have h1 := mul_le_mul_of_nonneg_left (hU x hz) hσ.le
    rw [lineModel_diagonal_form (by omega : 0<N) s z]
    simp only [modelEulerGram,ht]
    apply le_trans _ h1
    change modelGain c*L^2*‖z‖^2 ≤ ConditionalGoldbach.singularSeries N*(b*a*L*‖x‖^2)
    have h2 := mul_le_mul hscale hx (mul_nonneg (sq_nonneg d) (sq_nonneg ‖z‖)) (mul_pos hσ hb).le
    change L/(4*c)*(d^2*‖z‖^2) ≤ ConditionalGoldbach.singularSeries N*b*‖x‖^2 at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos ha hL).le
    change 1/(4*c)*a*d^2*L^2*‖z‖^2 ≤ _
    convert h3 using 1 <;> ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_shifted_model_lower


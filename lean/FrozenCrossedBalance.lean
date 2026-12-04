import RemoteCrossedPartIntegral
import RemoteFejerFourScale

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction
open scoped SchwartzMap Topology

namespace LiLiuRemoteSelberg

/-- Normalized excess of congruent over opposite crossed-semiprime mass. -/
def crossedBalance (W : 𝓢(ℝ,ℂ)) (r N M : ℕ) (X c L T : ℝ) :=
  T*((∫ x, crossedPart W (2*r) N M X c L T x false) -
     ∫ x, crossedPart W (2*r) N M X c L T x true)/(r:ℝ)^2

theorem crossed_balance_scale {D c K : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0<K)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x, (W x).im=0 ∧ 0≤(W x).re) :
    ∃ C : ℝ, 0<C ∧ ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let T := K*L
      ∀ r : ℕ, 0<r → (r:ℝ) ≤ 2*L^2 →
        (-(ε*(r:ℝ)*L^4) ≤ crossedBalance W r N ⌊X⌋₊ X c L T) ∧
          crossedBalance W r N ⌊X⌋₊ X c L T ≤ C*(r:ℝ)^2*L^4 := by
  obtain ⟨C,hC,hcros⟩ := eventually_crossed_difference_scale hD hc hK W hw
  refine ⟨C,hC,?_⟩
  intro ε hε
  filter_upwards [hcros ε hε,eventually_ge_atTop (2:ℕ)] with N h hn
  intro inst he hg L X T r hpos hr
  have hT : 0<T := mul_pos hK (Real.log_pos (by exact_mod_cast hn))
  have h' := h inst he hg r hr
  let d := T*((∫ x, crossedPart W (2*r) N ⌊X⌋₊ X c L T x false) -
             ∫ x, crossedPart W (2*r) N ⌊X⌋₊ X c L T x true)
  dsimp only at h'
  rw [integral_crossed_difference W (2*r) N ⌊X⌋₊ X c L hT] at h'
  change -(ε*(r:ℝ)^3*L^4) ≤ d ∧ d ≤ C*(r:ℝ)^4*L^4 at h'
  have hrr : 0<(r:ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr hpos)
  change _ ≤ d/(r:ℝ)^2 ∧ d/(r:ℝ)^2 ≤ _
  exact ⟨(le_div_iff₀ hrr).mpr (by linarith only [h'.1]),
    (div_le_iff₀ hrr).mpr (by linarith only [h'.2])⟩

theorem crossed_balance_suffices {c K : ℝ} (hc : 1<c) (hK : 0<K) :
    ∃ (b : ℝ) (W : 𝓢(ℝ,ℂ)) (D : ℝ), 0<b ∧ (∀ x, 1≤|x| → W x=0) ∧
      (∀ x, ‖W x‖≤1) ∧ (∀ x, (W x).im=0 ∧ 0≤(W x).re) ∧ 1≤D ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N →
        let L := Real.log N
        let k := max 1 ⌊L^2⌋₊
        let r := 2*k
        let T := K*L
        let X := Real.exp (D*L)
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
        crossedBalance W r N ⌊X⌋₊ X c L T ≤ b^2*modelGain c^2/8192*(r:ℝ)*L^4) → Goal) := by
  obtain ⟨b,W,D,hb,hw,hw',hreal,hD,hfull⟩ := crossed_semiprime_suffices hc hK
  refine ⟨b,W,D,hb,hw,hw',hreal,hD,?_⟩
  intro hsmall
  apply hfull
  filter_upwards [hsmall,eventually_ge_atTop (2:ℕ)] with N h hn
  intro inst he hl hg L k r T X hm
  have hT : 0<T := mul_pos hK (Real.log_pos (by exact_mod_cast hn))
  have hr : 0<(r:ℝ) := by dsimp [r,k]; positivity
  have h' := h inst he hl hg hm
  change crossedBalance W r N ⌊X⌋₊ X c L T ≤ b^2*modelGain c^2/8192*(r:ℝ)*L^4 at h'
  unfold crossedBalance at h'
  have hh := (div_le_iff₀ (sq_pos_of_pos hr)).mp h'
  rw [integral_crossed_difference W (2*r) N ⌊X⌋₊ X c L hT]
  apply hh.trans_eq
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.crossed_balance_scale
#print axioms LiLiuRemoteSelberg.crossed_balance_suffices

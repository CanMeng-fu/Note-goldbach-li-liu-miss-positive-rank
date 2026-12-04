import RemoteShortRectangleRemainder
import FrozenExtendedProductRank

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

def shortRectangleBudget (c : ℝ) (M : ℕ) := (modelGain c/2048)^2/(67108864*(M:ℝ)^2)

/-- A single signed local correlation with both the extended product
restriction and the larger two-sign determinant deletion suffices. -/
theorem extended_short_rectangle_suffices {δ ρ D K : ℝ} (hδ : 0<δ) (hρ : 0<ρ) (hρ' : ρ<3/2)
    (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ (h : ℝ) (M : ℕ), 0<h ∧ 0<M ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          let L := Real.log N
          let H := L/(32*c*((2*k:ℕ)+1:ℝ))
          ∃ v : ℝ, |v|≤K*L ∧ shortRectangleRemainder N ⌊(N:ℝ)/L^5⌋₊ D (c/L) v H
            (extendedShiftWeight N δ ρ h) ≤ shortRectangleBudget c M*L^2) → Goal) := by
  filter_upwards [extended_product_window_suffices hδ hρ hρ' hD hK] with c hc
  obtain ⟨hc,h,hh,hcrit⟩ := hc
  let M := ⌈2*D*c⌉₊+1
  have hM : 0<M := Nat.succ_pos _
  have hs : 2*D*c≤(M:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hcp := zero_lt_one.trans hc
  let g := modelGain c/2048
  let B := shortRectangleBudget c M
  let C := 2928*D^4*(1+D)^2
  have hg : 0<g := div_pos (modelGain_pos hcp) (by norm_num)
  have hB : 0<B := by dsimp only [B,shortRectangleBudget]; positivity [modelGain_pos hcp]
  have hlog : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨hc,h,M,hh,hM,fun hwin => hcrit ?_⟩
  filter_upwards [hwin,eventually_short_rectangle_remainder (D:=D) (by linarith),eventually_twice_frozen_rank_le,
    hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (C/B),hl.eventually_ge_atTop (1/Real.log (3/2)),eventually_ge_atTop (2:ℕ)]
    with N hwin hrem hr' hL1 hbud hsize hn
  intro inst he hN hgrh k hm
  let L := Real.log N
  let r := 2*k
  let H := L/(32*c*((r:ℝ)+1))
  let w := extendedShiftWeight N δ ρ h
  let τ := g*L^2
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hτ : 0<τ := mul_pos hg (sq_pos_of_pos hL)
  have hrp : 1≤r := by dsimp only [r,k]; omega
  have hHp : 0<H := by dsimp only [H]; positivity
  have hHW : H≤Real.log (3/2) := by
    apply le_trans (b:=1/L) _ ((div_le_iff₀ hL).mpr (by
      have hh := (div_le_iff₀ hlog).mp (show 1/Real.log (3/2)≤L from hsize)
      linarith only [hh]))
    apply (div_le_div_iff₀ (by positivity) hL).mpr
    have h₁ := Nat.lt_floor_add_one (L^2)
    have h₂ : (⌊L^2⌋₊:ℝ)≤r := Nat.cast_le.mpr (show ⌊L^2⌋₊≤r by dsimp only [r,k,L]; omega)
    have h₃ := mul_le_mul_of_nonneg_right (show (1:ℝ)≤32*c by linarith only [hc])
      (show 0≤(r:ℝ)+1 by positivity)
    linarith only [h₁,h₂,h₃]
  have hw (p q : ℕ) : |w p q|≤1 := by
    dsimp only [w,extendedShiftWeight]; split_ifs
    · norm_num
    · exact largeShiftWindowWeight_abs_le hL1 hδ (by norm_num) h p q
  obtain ⟨v,hv,hvE⟩ := hwin inst he hN hgrh hm
  have hcb : C*L≤B*L^2 := by
    have hh := (div_le_iff₀ hB).mp (show C/B≤L from hbud)
    linarith only [mul_le_mul_of_nonneg_right hh hL.le]
  have hdiff := hrem he H hHp.le hHW (c/L) (div_nonneg hcp.le hL.le) v w hw
  have hE : localEdgeEnergy N D (c/L) v H w≤2*B*L^2 := by
    change shortRectangleRemainder N _ D (c/L) v H w≤B*L^2 at hvE
    change |localEdgeEnergy N D (c/L) v H w-shortRectangleRemainder N _ D (c/L) v H w|≤C*L at hdiff
    linarith only [(abs_le.mp hdiff).2,hvE,hcb]
  let t (j : Fin r) := gridHeight c L j
  let A := edgeMatrix N D (c/L) t w v
  have hF := (prime_rectangle_energy (r:=r) (by omega : 1<N) hcp hM hs (c/L) v w).trans
    (rectangle_scale_price (B:=g^2/256) hM (by positivity) hrp hr' (hE.trans_eq (by
      dsimp only [g,B,shortRectangleBudget]; ring)))
  obtain ⟨V,hd,hV⟩ := frobenius_subspace A hτ
  refine ⟨v,hv,V,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hτ)).mp
    exact (hd.trans hF).trans_eq (by dsimp only [τ]; ring)
  · intro z hz
    have low := (abs_le.mp (hV z hz)).1
    change -g*L^2*‖z‖^2 ≤ weightedPrimeOff N D (fun j => line (c/L) (t j+v)) z w
    rw [←offHeightSum_re,off_height_sum_matrix]
    simpa only [edgeMatrixForm,A,τ,neg_mul] using low

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.extended_short_rectangle_suffices

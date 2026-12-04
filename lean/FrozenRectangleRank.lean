import RemotePrimeRectangles
import FrozenEdgeDeterminantRank

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

def RectangleFloor (δ ρ c K D h : ℝ) (M N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  let H := L/(32*c*((r:ℝ)+1))
  ∃ v : ℝ, |v|≤K*L ∧ 16*(32*(M:ℝ)*((r:ℝ)+1))^2*
    localEdgeEnergy N D (c/L) v H (largeShiftWindowWeight N δ ρ h) ≤
      (modelGain c/512)^2/64*(r:ℝ)*L^4

private theorem large_shift_of_rectangles {δ ρ c K D h : ℝ} {M N k : ℕ}
    (hN : 1<N) (hc : 0<c) (hM : 0<M) (hscale : 2*D*c≤(M:ℝ))
    (hR : RectangleFloor δ ρ c K D h M N k) : LargeShiftFloor δ ρ c K D h N k := by
  let L := Real.log N
  let r := 2*k
  let t (i : Fin r) := gridHeight c L i
  let w := largeShiftWindowWeight N δ ρ h
  let g := modelGain c/512
  let τ := g*L^2
  have hL : 0<L := Real.log_pos (by exact_mod_cast hN)
  have hg : 0<g := div_pos (modelGain_pos hc) (by norm_num)
  have hτ : 0<τ := mul_pos hg (sq_pos_of_pos hL)
  obtain ⟨v,hv,hr⟩ := hR
  let A := edgeMatrix N D (c/L) t w v
  have hF := (prime_rectangle_energy (r:=r) hN hc hM hscale (c/L) v w).trans hr
  obtain ⟨V,hd,hV⟩ := frobenius_subspace A hτ
  refine ⟨v,hv,V,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hτ)).mp
    exact (hd.trans hF).trans_eq (by dsimp only [τ,g,L]; ring)
  · intro z hz
    have low := (abs_le.mp (hV z hz)).1
    change -g*L^2*‖z‖^2 ≤ weightedPrimeOff N D (fun i => line (c/L) (t i+v)) z w
    rw [←offHeightSum_re,off_height_sum_matrix]
    simpa only [edgeMatrixForm,A,τ,neg_mul] using low

/-- For the full frozen statement it suffices to bound the signed local energy
where both endpoint logarithms fall within L/(32 c (2k+1)) of each other. -/
theorem rectangle_floor_suffices {δ ρ D K : ℝ} (hδ : 0<δ) (hρ : 0<ρ) (hρ' : ρ<1)
    (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ (h : ℝ) (M : ℕ), 0<h ∧ 0<M ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          RectangleFloor δ ρ c K D h M N k) → Goal) := by
  filter_upwards [large_shift_floor_suffices hδ hρ hρ' hD hK] with c hc
  obtain ⟨hc,h,hh,hcrit⟩ := hc
  let M := ⌈2*D*c⌉₊+1
  have hM : 0<M := Nat.succ_pos _
  have hs : 2*D*c≤(M:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨hc,h,M,hh,hM,fun hr => hcrit ?_⟩
  filter_upwards [hr,eventually_ge_atTop (2:ℕ)] with N hr hN
  intro inst he hlarge hgrh k hm
  exact large_shift_of_rectangles (by omega) (zero_lt_one.trans hc) hM hs (hr inst he hlarge hgrh hm)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.rectangle_floor_suffices

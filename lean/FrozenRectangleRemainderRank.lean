import FrozenRectangleRank
import RemoteRectangleRemainder

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

def rectangleBudget (c : ℝ) (M : ℕ) : ℝ := (modelGain c/512)^2/(16777216*(M:ℝ)^2)

private theorem rectangle_price {L g q : ℝ} {M r : ℕ} (hM : 0<M)
    (hr : 1≤r) (hr' : (r:ℝ)≤2*L^2) (hq : q≤2*(g^2/(16777216*(M:ℝ)^2))*L^2) :
    16*(32*(M:ℝ)*((r:ℝ)+1))^2*q≤g^2/64*(r:ℝ)*L^4 := by
  have hm : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hrr : (r:ℝ)+1≤2*r := by exact_mod_cast (by omega : r+1≤2*r)
  have hh : ((r:ℝ)+1)^2≤(2*(r:ℝ))^2 := pow_le_pow_left₀ (by positivity) hrr 2
  have hbud : 0≤2*(g^2/(16777216*(M:ℝ)^2))*L^2 := by positivity
  calc
    _ ≤ 16*(32*(M:ℝ)*((r:ℝ)+1))^2*(2*(g^2/(16777216*(M:ℝ)^2))*L^2) := by gcongr
    _ ≤ 16*(32*(M:ℝ)*(2*r))^2*(2*(g^2/(16777216*(M:ℝ)^2))*L^2) := by gcongr
    _ = g^2/128*(r:ℝ)*L^2*(r:ℝ) := by field_simp; ring
    _ ≤ g^2/128*(r:ℝ)*L^2*(2*L^2) := by gcongr
    _ = _ := by ring

/-- It suffices to estimate the remaining signed near-endpoint correlations by
a fixed multiple of L^2. All discarded small-determinant rows cost only O(L). -/
theorem rectangle_remainder_suffices {δ ρ D K : ℝ} (hδ : 0<δ) (hρ : 0<ρ) (hρ' : ρ<1)
    (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ (h : ℝ) (M : ℕ), 0<h ∧ 0<M ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          let L := Real.log N
          let H := L/(32*c*((2*k:ℕ)+1:ℝ))
          ∃ v : ℝ, |v|≤K*L ∧ localEdgeRemainder N ⌊(N:ℝ)/L^5⌋₊ D (c/L) v H
            (largeShiftWindowWeight N δ ρ h) ≤ rectangleBudget c M*L^2) → Goal) := by
  filter_upwards [rectangle_floor_suffices hδ hρ hρ' hD hK] with c hc
  obtain ⟨hc,h,M,hh,hM,hcrit⟩ := hc
  have hcp := zero_lt_one.trans hc
  let C := 288*D^4*(1+D)^2
  let B := rectangleBudget c M
  have hb : 0<B := by dsimp [B,rectangleBudget]; positivity [modelGain_pos hcp]
  have hlog : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨hc,h,M,hh,hM,fun hs => hcrit ?_⟩
  filter_upwards [hs,eventually_rectangle_remainder (D:=D) (by linarith),eventually_twice_frozen_rank_le,
    hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (C/B),hl.eventually_ge_atTop (1/Real.log (3/2))] with N hs hrem hr' hL hbud hsize
  intro inst he hN hgrh k hm
  let L := Real.log N
  let r := 2*k
  let H := L/(32*c*((r:ℝ)+1))
  let w := largeShiftWindowWeight N δ ρ h
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hrp : 1≤r := by dsimp only [r,k]; omega
  have hrL : L^2≤(r:ℝ)+1 := by
    have h := Nat.lt_floor_add_one (L^2)
    have hx : ⌊L^2⌋₊ ≤ r := by dsimp only [r,k,L]; omega
    have hc' : (⌊L^2⌋₊:ℝ)≤r := Nat.cast_le.mpr hx
    linarith only [h,hc']
  have hHp : 0<H := by dsimp [H]; positivity
  have hHu : H≤Real.log (3/2) := by
    change 1/Real.log (3/2)≤L at hsize
    have h1 := (div_le_iff₀ hlog).mp hsize
    have h2 := mul_le_mul_of_nonneg_right h1 hLp.le
    have h3 := mul_le_mul_of_nonneg_right hrL hlog.le
    have h4 := mul_le_mul_of_nonneg_left (show (1:ℝ)≤32*c by linarith only [hc])
      (mul_nonneg hlog.le (show 0≤(r:ℝ)+1 by positivity))
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h2,h3,h4]
  have hcb : C*L≤B*L^2 := by
    change C/B≤L at hbud
    have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hbud) hLp.le
    linarith only [he]
  obtain ⟨v,hv,hu⟩ := hs inst he hN hgrh hm
  have hd := hrem he H hHp.le hHu (c/L) (div_nonneg hcp.le hLp.le) v w (largeShiftWindowWeight_abs_le hL hδ hρ.le h)
  refine ⟨v,hv,rectangle_price hM hrp hr' ?_⟩
  change _ ≤ 2*B*L^2
  change localEdgeRemainder N _ D (c/L) v H w ≤ B*L^2 at hu
  change |localEdgeEnergy N D (c/L) v H w-localEdgeRemainder N _ D (c/L) v H w|≤C*L at hd
  linarith only [(abs_le.mp hd).2,hu,hcb]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.rectangle_remainder_suffices

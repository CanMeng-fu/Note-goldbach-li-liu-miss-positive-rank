import RemoteSievedRectangleEnergy
import FrozenRectangleRank

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

theorem rectangle_scale_price {L B q : ℝ} {M r : ℕ} (hM : 0<M) (hB : 0≤B)
    (hr : 1≤r) (hr' : (r:ℝ)≤2*L^2) (hq : q≤B/(131072*(M:ℝ)^2)*L^2) :
    16*(32*(M:ℝ)*((r:ℝ)+1))^2*q ≤ B*(r:ℝ)*L^4 := by
  have hm : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hrr : (r:ℝ)+1≤2*r := by exact_mod_cast (by omega : r+1≤2*r)
  calc
    _ ≤ 16*(32*(M:ℝ)*((r:ℝ)+1))^2*(B/(131072*(M:ℝ)^2)*L^2) := by gcongr
    _ ≤ 16*(32*(M:ℝ)*(2*r))^2*(B/(131072*(M:ℝ)^2)*L^2) := by gcongr
    _ = B/2*(r:ℝ)*L^2*(r:ℝ) := by field_simp; ring
    _ ≤ B/2*(r:ℝ)*L^2*(2*L^2) := by gcongr
    _ = _ := by ring

/-- The clipped low-product form costs an arbitrarily small fraction of modes
and an arbitrarily small quadratic error, at every common height. -/
theorem eventually_low_product_subspace {D c h ρ θ a : ℝ} (hD : 1≤D) (hc : 1<c) (hh : 0<h)
    (hρ : 0<ρ) (hρ' : ρ<3/2) (hθ : 0<θ) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → let L := Real.log N
      let r := 2*(max 1 ⌊L^2⌋₊)
      ∀ (v : ℝ) (w : ℕ→ℕ→ℝ), (∀ p q,|w p q|≤1) →
      (∀ p q, w p q≠0 → (p:ℝ)*q ≤ sievedProductCutoff N ρ ∧
        (shortLongRange N h p q ∨ shortLongRange N h q p)) →
      ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (_ ⧸ U):ℝ)≤θ*r ∧ ∀ z∈U,
        |weightedPrimeOff N D (fun j : Fin r => shiftPoint c L v j) z w|≤a*L^2*‖z‖^2 := by
  let M := ⌈2*D*c⌉₊+1
  have hM : 0<M := Nat.succ_pos _
  have hs : 2*D*c≤(M:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  let η := θ*a^2/(131072*(M:ℝ)^2)
  have hη : 0<η := by dsimp only [η]; positivity
  have hcp := zero_lt_one.trans hc
  filter_upwards [eventually_sieved_rectangle_energy hD hh hρ hρ' hη,eventually_twice_frozen_rank_le,
    eventually_ge_atTop (2:ℕ)] with N he hr' hN
  intro inst hEven L r v w hw hwr
  let H := L/(32*c*((r:ℝ)+1))
  let τ := a*L^2
  let t (j : Fin r) := gridHeight c L j
  let A := edgeMatrix N D (c/L) t w v
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hτ : 0<τ := mul_pos ha (sq_pos_of_pos hL)
  have hHp : 0<H := by dsimp only [H]; positivity
  have hrp : 1≤r := by dsimp only [r]; omega
  have hH : H≤1/L := by
    apply (div_le_div_iff₀ (by positivity) hL).mpr
    have h₁ := Nat.lt_floor_add_one (L^2)
    have h₂ : (⌊L^2⌋₊:ℝ)≤r := Nat.cast_le.mpr (show ⌊L^2⌋₊≤r by dsimp only [r]; omega)
    have h₃ := mul_le_mul_of_nonneg_right (show (1:ℝ)≤32*c by linarith only [hc])
      (show 0≤(r:ℝ)+1 by positivity)
    linarith only [h₁,h₂,h₃]
  have hE := he inst hEven (c/L) v H (div_nonneg hcp.le hL.le) hHp hH w hw hwr
  have hF := (prime_rectangle_energy (r:=r) (by omega : 1<N) hcp hM hs (c/L) v w).trans
    (rectangle_scale_price (L:=L) hM (mul_nonneg hθ.le (sq_nonneg a)) hrp hr' (abs_le.mp hE).2)
  obtain ⟨U,hd,hU⟩ := frobenius_subspace A hτ
  refine ⟨U,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hτ)).mp
    exact (hd.trans hF).trans_eq (by dsimp only [τ]; ring)
  · intro z hz
    change |weightedPrimeOff N D (fun j => line (c/L) (t j+v)) z w|≤τ*‖z‖^2
    rw [←offHeightSum_re,off_height_sum_matrix]
    simpa only [edgeMatrixForm,A] using hU z hz

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_low_product_subspace

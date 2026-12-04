import RemoteLargePrimeEntryMass
import RemoteSelbergGridEntries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Filter Finset MeasureTheory

namespace LiLiuRemoteSelberg

/-- The total squared mass of a translated window of width `1/T`. -/
theorem local_ratio_window_sq (W : ℝ → ℂ) (a : ℂ) (ξ : ℝ) {T : ℝ} (hT : 0 < T) :
    T * (∫ x : ℝ, ‖a * W ((x-ξ)/(1/T))‖^2) = ‖a‖^2 * ∫ x : ℝ, ‖W x‖^2 := by
  have hshift : (∫ x : ℝ, ‖W ((x-ξ)/(1/T))‖^2) = ∫ x : ℝ, ‖W (x/(1/T))‖^2 := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self (fun x : ℝ => ‖W (x/(1/T))‖^2) (-ξ))
  have hscale := Measure.integral_comp_div (fun x : ℝ => ‖W x‖^2) (1/T)
  simp only [norm_mul, mul_pow, integral_const_mul, hshift, hscale, smul_eq_mul,
    abs_of_pos (one_div_pos.mpr hT)]
  field_simp

private theorem local_ratio_diagonal_of_mass {N M r : ℕ} {X C : ℝ} (s : Fin r → ℂ)
    (hC : 0 ≤ C) (hmass : ∀ i j, (∑ p, ∑ q, ‖edgeEntry N M X (s i) (s j) p q‖^2) ≤ C)
    (ξ : ℕ → ℕ → ℝ) (W : ℝ → ℂ) {B T : ℝ} (hW : (∫ x : ℝ, ‖W x‖^2) ≤ B) (hT : 0 < T) :
    T * (∑ i, ∑ j, ∑ p, ∑ q, ∫ x : ℝ,
      ‖edgeEntry N M X (s i) (s j) p q *
        W ((x-ξ p.val q.val)/(1/T))‖^2) ≤
      (r : ℝ)^2 * B * C := by
  have hentry (i j : Fin r) :
      (∑ p, ∑ q, ‖edgeEntry N M X (s i) (s j) p q‖^2 * (∫ x : ℝ, ‖W x‖^2)) ≤
        B * C := by
    simp only [← sum_mul]
    rw [mul_comm B]
    exact mul_le_mul (hmass i j) hW (integral_nonneg fun x => sq_nonneg ‖W x‖) hC
  calc
    _ = ∑ i, ∑ j, ∑ p, ∑ q, ‖edgeEntry N M X (s i) (s j) p q‖^2 *
        (∫ x : ℝ, ‖W x‖^2) := by
      simp only [mul_sum, local_ratio_window_sq W _ _ hT]
    _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, B * C :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hentry i j
    _ = _ := by simp; ring

/-- The contribution from pairing each edge with itself, summed over the whole grid. -/
theorem local_ratio_diagonal_le {N M : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N) (hM : N ≤ M)
    {X : ℝ} (hX : 1 < X) {r : ℕ} (s : Fin r → ℂ) (hs : ∀ i, 0 ≤ (s i).re)
    (ξ : ℕ → ℕ → ℝ) (W : ℝ → ℂ) {B T : ℝ} (hW : (∫ x : ℝ, ‖W x‖^2) ≤ B) (hT : 0 < T) :
    T * (∑ i, ∑ j, ∑ p, ∑ q, ∫ x : ℝ,
      ‖edgeEntry N M X (s i) (s j) p q *
        W ((x-ξ p.val q.val)/(1/T))‖^2) ≤
      (r : ℝ)^2 * B * (12*(1+Real.log M)^6/(N : ℝ)) :=
  local_ratio_diagonal_of_mass s (by positivity) (fun i j => edgeEntry_sq_mass_le he hN hM hX
    (hs i) (hs j)) ξ W hW hT

/-- The same-edge part is uniformly negligible on every grid with at most `2 log² N` points. -/
theorem eventually_local_ratio_diagonal_le {D c ε : ℝ} (hD : 1 ≤ D) (hc : 0 < c)
    (hε : 0 < ε) (W : ℝ → ℂ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      ∀ (r : ℕ), (r : ℝ) ≤ 2*L^2 → ∀ (ξ : ℕ → ℕ → ℝ) (T : ℝ), 0 < T →
        T * (∑ i : Fin r, ∑ j : Fin r, ∑ p, ∑ q, ∫ x : ℝ,
          ‖edgeEntry N M X (gridPoint c L i) (gridPoint c L j) p q *
            W ((x-ξ p.val q.val)/(1/T))‖^2) ≤ ε*(r : ℝ)*L^4 := by
  let B := 1 + ∫ x : ℝ, ‖W x‖^2
  have hW₀ : 0 ≤ ∫ x : ℝ, ‖W x‖^2 := integral_nonneg fun x => sq_nonneg ‖W x‖
  have hB : 0 < B := by dsimp [B]; linarith
  have hW : (∫ x : ℝ, ‖W x‖^2) ≤ B := by dsimp [B]; linarith
  let δ := ε/(2*B)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hcancel : B*δ = ε/2 := by dsimp only [δ]; field_simp
  filter_upwards [eventually_edgeEntry_sq_mass_le hD hδ, eventually_ge_atTop (2 : ℕ)]
    with N hmass hN
  intro inst he L X M r hr ξ T hT
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let s (i : Fin r) := gridPoint c L i
  have hs (i : Fin r) : 0 ≤ (s i).re := by
    simpa [s, gridPoint, ConditionalGoldbach.line] using (div_nonneg hc.le hL.le)
  have hh := local_ratio_diagonal_of_mass (N := N) (M := M) (X := X) s
    (mul_nonneg hδ.le (sq_nonneg L)) (fun i j => hmass inst he (s i) (s j) (hs i) (hs j))
    ξ W hW hT
  apply hh.trans
  calc
    (r : ℝ)^2*B*(δ*L^2) = (r : ℝ)^2*(B*δ)*L^2 := by ring
    _ = (r : ℝ)^2*(ε/2)*L^2 := by rw [hcancel]
    _ ≤ ε*(r : ℝ)*L^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (r : ℝ)*(ε/2)*L^2 by positivity)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.local_ratio_window_sq
#print axioms LiLiuRemoteSelberg.local_ratio_diagonal_le
#print axioms LiLiuRemoteSelberg.eventually_local_ratio_diagonal_le

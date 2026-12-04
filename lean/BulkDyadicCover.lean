import Mathlib

open Finset Filter

namespace LiLiuBulk

/-- All integer points of the closed interval [13x/12, 5x/4]. -/
def localWindow (x : ℕ) : Finset ℕ := Icc ((13*x + 11) / 12) (5*x / 4)

private lemma mem_localWindow {n x : ℕ} :
    n ∈ localWindow x ↔ 13*x ≤ 12*n ∧ 4*n ≤ 5*x := by
  simp only [localWindow, mem_Icc]
  omega

/-- Ten windows centered at integer multiples of floor(X/12) cover the full dyadic interval. -/
theorem dyadic_subset_windows {X : ℕ} (hX : 288 ≤ X) :
    Ico X (2*X) ⊆ (Icc 11 20).biUnion (fun j => localWindow (j * (X/12))) := by
  intro n h
  obtain ⟨hnlo, hnhi⟩ := mem_Ico.mp h
  let K := X / 12
  have hK : 0 < K := by dsimp [K]; omega
  let q := n / K
  have hqlo : 12 ≤ q := (Nat.le_div_iff_mul_le hK).2 (by dsimp [K]; omega)
  have hqhi : q < 25 := (Nat.div_lt_iff_lt_mul hK).2 (by dsimp [K]; omega)
  have hfloor : q * K ≤ n := Nat.div_mul_le_self n K
  have hceil : n < (q + 1) * K := (Nat.div_lt_iff_lt_mul hK).1 (Nat.lt_succ_self q)
  let j := (4*q + 8) / 5
  have hj : j ∈ Icc 11 20 := mem_Icc.mpr (by dsimp [j]; omega)
  have jl : 13*j ≤ 12*q := by
    by_cases hq : q = 12
    · simp [j, hq]
    · dsimp [j]; omega
  have ju : 4*(q+1) ≤ 5*j := by dsimp [j]; omega
  refine mem_biUnion.mpr ⟨j, hj, mem_localWindow.mpr ⟨?_, ?_⟩⟩
  · calc
      13*(j*K) = (13*j)*K := (Nat.mul_assoc ..).symm
      _ ≤ (12*q)*K := Nat.mul_le_mul_right K jl
      _ = 12*(q*K) := Nat.mul_assoc ..
      _ ≤ 12*n := Nat.mul_le_mul_left 12 hfloor
  · calc
      4*n ≤ 4*((q+1)*K) := Nat.mul_le_mul_left 4 hceil.le
      _ = (4*(q+1))*K := (Nat.mul_assoc ..).symm
      _ ≤ (5*j)*K := Nat.mul_le_mul_right K ju
      _ = 5*(j*K) := Nat.mul_assoc ..

private lemma window_bound {X x : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hx : 2 ≤ x) (hlo : X ≤ 2*x) (hhi : x ≤ 2*X) (hX : 2 ≤ X) :
    C * x / (Real.log x)^21 ≤ (2^22*C) * X / (Real.log X)^21 := by
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hXx : (X : ℝ) ≤ 2*x := by exact_mod_cast hlo
  have hxX : (x : ℝ) ≤ 2*X := by exact_mod_cast hhi
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlX : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog : Real.log X ≤ 2*Real.log x := by
    have hsq : (X : ℝ) ≤ (x : ℝ)^2 := hXx.trans (by nlinarith [sq_nonneg ((x:ℝ)-2)])
    simpa [Real.log_pow] using Real.log_le_log (by positivity : (0:ℝ) < X) hsq
  have hp := pow_le_pow_left₀ hlX.le hlog 21
  rw [mul_pow] at hp
  apply (div_le_div_iff₀ (pow_pos hlx _) (pow_pos hlX _)).2
  calc
    C*x*(Real.log X)^21 ≤ (C*(2*X))*(2^21*(Real.log x)^21) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hxX hC) hp (by positivity) (by positivity)
    _ = _ := by ring

/-- Uniform local counting estimates imply the same logarithmic saving on all of [X,2X). -/
theorem dyadic_cover_bound (bad : ℕ → Prop) [DecidablePred bad] {C : ℝ} (hC : 0 ≤ C)
    (hlocal : ∀ᶠ x : ℕ in atTop, (((localWindow x).filter bad).card : ℝ) ≤
      C*x/(Real.log x)^21) :
    ∀ᶠ X : ℕ in atTop, (((Ico X (2*X)).filter bad).card : ℝ) ≤
      (10*2^22*C)*X/(Real.log X)^21 := by
  obtain ⟨x₀, h₀⟩ := eventually_atTop.mp hlocal
  filter_upwards [eventually_ge_atTop (max 288 (12*x₀))] with X hX
  have hX' : 288 ≤ X := le_trans (le_max_left ..) hX
  have h₀' : 12*x₀ ≤ X := le_trans (le_max_right ..) hX
  let win := fun j => (localWindow (j*(X/12))).filter bad
  have cover : (Ico X (2*X)).filter bad ⊆ (Icc 11 20).biUnion win := by
    intro n hn
    obtain ⟨hmem, hb⟩ := mem_filter.mp hn
    obtain ⟨j, hj, hwin⟩ := mem_biUnion.mp (dyadic_subset_windows hX' hmem)
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hwin,hb⟩⟩
  have hbound (j : ℕ) (hj : j ∈ Icc 11 20) :
      ((win j).card : ℝ) ≤ (2^22*C)*X/(Real.log X)^21 := by
    obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp hj
    have lo := Nat.mul_le_mul_right (X/12) hjlo
    have hi := Nat.mul_le_mul_right (X/12) hjhi
    exact (h₀ (j*(X/12)) (by omega)).trans
      (window_bound hC (by omega) (by omega) (by omega) (by omega))
  calc
    _ ≤ ∑ j ∈ Icc 11 20, ((win j).card : ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _j ∈ Icc (11 : ℕ) 20, (2^22*C)*X/(Real.log X)^21 := sum_le_sum hbound
    _ = _ := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
      push_cast
      ring

end LiLiuBulk

#print axioms LiLiuBulk.dyadic_subset_windows
#print axioms LiLiuBulk.dyadic_cover_bound

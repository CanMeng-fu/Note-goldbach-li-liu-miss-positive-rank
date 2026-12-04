import RemoteShortWindowCorrelation
import RemotePrimeHeightScale

noncomputable section
open Finset Filter Complex
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def offWindowCorrelation {ι : Type*} [DecidableEq ι] (T : ℝ) (S : Finset ι)
    (a : ι → ℂ) (w : ι → ℝ) : ℝ :=
  (∑ x ∈ S, ∑ y ∈ S, if x ≠ y then
    a x*conj (a y)*(‖heightWindow T (w x-w y)‖^2:ℝ) else 0).re

/-- The diagonal of the squared Fourier window contributes exactly the
unweighted sum of squared coefficient norms. -/
theorem windowCorrelation_eq_diagonal_add_off {ι : Type*} [DecidableEq ι]
    {T : ℝ} (hT : 0<T) (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) :
    windowCorrelation T S a w = (∑ x ∈ S, ‖a x‖^2) + offWindowCorrelation T S a w := by
  let A (x y : ι) := a x*conj (a y)*(‖heightWindow T (w x-w y)‖^2:ℝ)
  have hd (x : ι) : (A x x).re = ‖a x‖^2 := by
    simp only [A,sub_self,heightWindow_zero hT,norm_one,one_pow,Complex.ofReal_one,mul_one,
      Complex.mul_conj',← Complex.ofReal_pow, Complex.ofReal_re]
  have hsplit (x y : ι) : (A x y).re =
      (if y=x then ‖a x‖^2 else 0)+(if x≠y then A x y else 0).re := by
    by_cases he : x=y
    · subst y
      simp [hd]
    · simp [he,Ne.symm he]
  change (∑ x ∈ S, ∑ y ∈ S, A x y).re = _ + (∑ x ∈ S, ∑ y ∈ S, if x≠y then A x y else 0).re
  simp only [Complex.re_sum]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  calc
    _ = ∑ y ∈ S, ((if y=x then ‖a x‖^2 else 0)+(if x≠y then A x y else 0).re) :=
      sum_congr rfl fun y _ => hsplit x y
    _ = _ := by simp [sum_add_distrib,hx]

/-- Uniform scalar budget for the diagonal correlation of all r² entries. -/
theorem eventually_prime_window_diagonal_scale {D η : ℝ} (hD : 1 ≤ D) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ 2*(Real.log N)^2 →
      let M := ⌊Real.exp (D*Real.log N)⌋₊
      (r:ℝ)^2*(12*(1+Real.log M)^6/(N:ℝ)) ≤ η*(r:ℝ)*(Real.log N)^4 := by
  filter_upwards [eventually_prime_height_scale hD (Real.sqrt_pos.mpr hη)] with N h
  intro r hr M
  by_cases hzero : r=0
  · simp [hzero]
  let T := primeHeight N 0 M
  let L := Real.log (N:ℝ)
  let B := 12*(1+Real.log M)^6/(N:ℝ)
  have ht : 0<T := zero_lt_one.trans_le (le_max_left _ _)
  have hsharp := h 0 r hr
  change (r:ℝ)^2*(T+2*(M:ℝ)^2*(primeRatioPairs N 0 M).card)*B ≤ T*(Real.sqrt η)^2*L^4 at hsharp
  rw [Real.sq_sqrt hη.le] at hsharp
  have hm : T*((r:ℝ)^2*B) ≤ T*(η*L^4) := calc
    _ = (r:ℝ)^2*T*B := by ring
    _ ≤ (r:ℝ)^2*(T+2*(M:ℝ)^2*(primeRatioPairs N 0 M).card)*B := by
      have hB : 0 ≤ B := by dsimp [B]; positivity
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ T*η*L^4 := hsharp
    _ = _ := by ring
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast (by omega : 1≤r)
  exact ((mul_le_mul_iff_right₀ ht).mp hm).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hη.le hr1) (by positivity))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.windowCorrelation_eq_diagonal_add_off
#print axioms LiLiuRemoteSelberg.eventually_prime_window_diagonal_scale

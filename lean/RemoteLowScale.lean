import Mathlib

noncomputable section
open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

def lowMax (N : ℕ) : ℕ := ⌊Real.sqrt (Real.log N)⌋₊

/-- One conductor threshold controls all integer heights through the square root of log N. -/
theorem eventually_low_scale {B η θ : ℝ} (hB : 0 < B) (hη : 0 < η) (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ lowMax N ∧ ∀ H : ℕ, 1 ≤ H → H ≤ lowMax N →
      B*((H:ℝ)+1)*Real.sqrt H*Real.log ((H:ℝ)*N) ≤ η*θ*(Real.log N)^2 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hroot := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hlog)
  filter_upwards [eventually_ge_atTop (1:ℕ),hlog.eventually_ge_atTop 1,
    hroot.eventually_ge_atTop (4*B/(η*θ))] with N hN hL hr
  let L := Real.log (N:ℝ)
  let R := Real.sqrt (Real.sqrt L)
  change 1 ≤ L at hL
  change 4*B/(η*θ) ≤ R at hr
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hl : 0 ≤ L := by linarith
  have hs : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hS2 : (Real.sqrt L)^2 = L := Real.sq_sqrt hl
  have hsN : Real.sqrt L ≤ (N:ℝ) :=
    (Real.sqrt_le_self_iff.mpr (.inr hL)).trans ((Real.log_le_sub_one_of_pos hn).trans (by linarith))
  refine ⟨Nat.le_floor (by simpa only [Nat.cast_one] using hs),?_⟩
  intro H hH hMax
  have hH0 : (0:ℝ) < H := by exact_mod_cast hH
  have hHs : (H:ℝ) ≤ Real.sqrt L :=
    (Nat.cast_le.mpr hMax).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hHsum : (H:ℝ)+1 ≤ 2*Real.sqrt L := by linarith
  have hHsqrt : Real.sqrt H ≤ R := Real.sqrt_le_sqrt hHs
  have hHNlog : Real.log ((H:ℝ)*N) ≤ 2*L := by
    rw [Real.log_mul hH0.ne' hn.ne']
    have hh := Real.log_le_log hH0 (hHs.trans hsN)
    change Real.log (H:ℝ)+L ≤ 2*L
    linarith only [hh]
  have hbudget : 4*B ≤ η*θ*R := by
    simpa only [mul_comm R] using (div_le_iff₀ (mul_pos hη hθ)).mp hr
  calc
    _ ≤ B*(2*Real.sqrt L)*R*(2*L) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hHsum hB.le) hHsqrt
        (Real.sqrt_nonneg _) (by positivity)) hHNlog (Real.log_nonneg (by
          exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hH) (by exact_mod_cast hN)))
          (by positivity)
    _ = (4*B)*(Real.sqrt L*R*L) := by ring
    _ ≤ (η*θ*R)*(Real.sqrt L*R*L) := mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = η*θ*(Real.log N)^2 := by
      change _ = η*θ*L^2
      calc
        _ = η*θ*((R^2*Real.sqrt L)*L) := by ring
        _ = _ := by rw [hR2, ← sq, hS2]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_low_scale

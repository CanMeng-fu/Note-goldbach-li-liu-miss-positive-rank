import RemoteLowPairMass
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open ConditionalGoldbach Finset

namespace LiLiuRemoteSelberg

theorem close_shift_mass_le {M N J : ℕ} {L₀ : ℝ} (hL : 0 ≤ L₀)
    (hΛ : ∀ n ∈ Icc 1 M, mangoldt n ≤ L₀) :
    (∑ p ∈ Icc 1 M, ∑ j ∈ Icc 1 J, lowAmplitude p * lowAmplitude (p+j*N) *
      (if p+j*N ≤ M then 1 else 0)) ≤ (J : ℝ) * L₀^2 * (1 + Real.log M) := by
  have point (p : ℕ) (hp : p ∈ Icc 1 M) (j : ℕ) :
      lowAmplitude p * lowAmplitude (p+j*N) * (if p+j*N ≤ M then 1 else 0) ≤
        L₀^2 * (p : ℝ)⁻¹ := by
    by_cases hcut : p+j*N ≤ M
    · let q := p+j*N
      have hpq : p ≤ q := Nat.le_add_right _ _
      have hq : q ∈ Icc 1 M := mem_Icc.mpr ⟨(mem_Icc.mp hp).1.trans hpq, hcut⟩
      have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hp).1
      have hroot : Real.sqrt p ≤ Real.sqrt q := Real.sqrt_le_sqrt (Nat.cast_le.mpr hpq)
      have hden : (p : ℝ) ≤ Real.sqrt p * Real.sqrt q := by
        simpa only [Real.mul_self_sqrt hpR.le] using
          mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg (p : ℝ))
      rw [ite_eq_left hcut, mul_one, ← div_eq_mul_inv]
      change (mangoldt p / Real.sqrt p) * (mangoldt q / Real.sqrt q) ≤ _
      rw [div_mul_div_comm]
      exact div_le_div₀ (sq_nonneg L₀)
        ((mul_le_mul (hΛ p hp) (hΛ q hq) ArithmeticFunction.vonMangoldt_nonneg hL).trans_eq
          (sq L₀).symm) hpR hden
    · simp only [ite_eq_right hcut, mul_zero]
      positivity
  have hh : (∑ p ∈ Icc 1 M, (p : ℝ)⁻¹) ≤ 1 + Real.log M := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  calc
    _ ≤ ∑ p ∈ Icc 1 M, ∑ _j ∈ Icc 1 J, L₀^2 * (p : ℝ)⁻¹ :=
      sum_le_sum fun p hp => sum_le_sum fun j _ => point p hp j
    _ = (J : ℝ) * L₀^2 * ∑ p ∈ Icc 1 M, (p : ℝ)⁻¹ := by
      simp [mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

def closeDifference (N J p q : ℕ) : Prop :=
  ∃ j ∈ Icc 1 J, q = p+j*N ∨ p = q+j*N

instance (N J p q : ℕ) : Decidable (closeDifference N J p q) := by
  unfold closeDifference
  infer_instance

theorem close_shift_double_mass {M N J : ℕ} (_hN : 0 < N) {L₀ : ℝ} (hL : 0 ≤ L₀)
    (hΛ : ∀ n ∈ Icc 1 M, mangoldt n ≤ L₀) :
    (∑ p ∈ Icc 1 M, ∑ q ∈ Icc 1 M, if closeDifference N J p q then
      lowAmplitude p * lowAmplitude q else 0) ≤ 2 * (J : ℝ) * L₀^2 * (1 + Real.log M) := by
  let F (p q j : ℕ) : ℝ := if q = p+j*N then lowAmplitude p * lowAmplitude q else 0
  let A (p q : ℕ) := ∑ j ∈ Icc 1 J, F p q j
  have hF (p q j : ℕ) : 0 ≤ F p q j := by
    dsimp only [F]
    split <;> first | exact mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _) | exact le_rfl
  have hA (p q : ℕ) : 0 ≤ A p q := sum_nonneg fun j _ => hF p q j
  have hsingle {p q j : ℕ} (hj : j ∈ Icc 1 J) (hq : q = p+j*N) :
      lowAmplitude p * lowAmplitude q ≤ A p q := by
    simpa only [F, ite_eq_left hq] using single_le_sum (fun i _ => hF p q i) hj
  have hpoint (p q : ℕ) :
      (if closeDifference N J p q then lowAmplitude p * lowAmplitude q else 0) ≤ A p q + A q p := by
    split_ifs with h
    · obtain ⟨j,hj,h | h⟩ := h
      · exact (hsingle hj h).trans (le_add_of_nonneg_right (hA q p))
      · rw [mul_comm]
        exact (hsingle hj h).trans (le_add_of_nonneg_left (hA p q))
    · exact add_nonneg (hA p q) (hA q p)
  have hsum : (∑ p ∈ Icc 1 M, ∑ q ∈ Icc 1 M, A p q) ≤ (J : ℝ) * L₀^2 * (1 + Real.log M) := by
    refine le_trans (le_of_eq ?_) (close_shift_mass_le (N := N) (J := J) hL hΛ)
    apply sum_congr rfl
    intro p hp
    simp only [A]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    have hpos : 1 ≤ p+j*N := (mem_Icc.mp hp).1.trans (Nat.le_add_right ..)
    simp [F, sum_ite_eq', hpos, mul_ite]
  calc
    _ ≤ ∑ p ∈ Icc 1 M, ∑ q ∈ Icc 1 M, (A p q + A q p) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => hpoint p q
    _ = (∑ p ∈ Icc 1 M, ∑ q ∈ Icc 1 M, A p q) + (∑ p ∈ Icc 1 M, ∑ q ∈ Icc 1 M, A p q) := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun p q => A q p)]
    _ ≤ _ := by linarith only [hsum]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.close_shift_mass_le
#print axioms LiLiuRemoteSelberg.close_shift_double_mass

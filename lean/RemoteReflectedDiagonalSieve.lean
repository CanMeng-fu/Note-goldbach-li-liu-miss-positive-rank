import SignedShiftSieve
import RemoteWindowMassSubspace
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open Finset Filter ConditionalGoldbach
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

def reflectedNear (N H p q : ℕ) : Prop :=
  N ∣ p+q ∧ p ≤ q+H ∧ q ≤ p+H ∧ p+q ≤ 4*p ∧ p+q ≤ 4*q

instance (N H p q : ℕ) : Decidable (reflectedNear N H p q) := by
  unfold reflectedNear
  infer_instance

private theorem comparable_amplitude {p q d M : ℕ} (hd : 0<d) (hp : 0<p) (hq : 0<q)
    (hpM : p≤M) (hqM : q≤M) (hp' : d≤4*p) (hq' : d≤4*q) :
    lowAmplitude p*lowAmplitude q ≤ 4*(Real.log M)^2/(d:ℝ) := by
  have h₁ : (d:ℝ)≤4*(p:ℝ) := by exact_mod_cast hp'
  have h₂ : (d:ℝ)≤4*(q:ℝ) := by exact_mod_cast hq'
  have hden : (d:ℝ) ≤ 4*(Real.sqrt p*Real.sqrt q) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
    have hmul := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hmul]
  have hMangoldt {k : ℕ} (hk : 0<k) (hm : k≤M) : mangoldt k ≤ Real.log M :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hm))
  have hnum := mul_le_mul (hMangoldt hp hpM) (hMangoldt hq hqM) ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg _)
  change mangoldt p/Real.sqrt p*(mangoldt q/Real.sqrt q) ≤ _
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq))) (Nat.cast_pos.mpr hd)]
  calc
    _ ≤ (Real.log M)^2*d := mul_le_mul_of_nonneg_right (by simpa only [sq] using hnum) (Nat.cast_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hden (sq_nonneg (Real.log M))]

/-- Along the line p+q=d only one interval of length 2H+1 is needed
when |p-q|≤H. The sieve applies uniformly in d and in the interval origin. -/
theorem reflected_diagonal_cell :
    ∃ H₀ : ℕ, ∀ {d H M : ℕ}, H₀≤2*H+1 → 0<H → 0<d → 2∣d →
      ∀ (E : Finset ℕ), (∀ p∈E, p.Prime ∧ (d-p).Prime ∧ p≤d ∧ p≤M ∧ d-p≤M ∧
        p≤d-p+H ∧ d-p≤p+H ∧ d≤4*p ∧ d≤4*(d-p)) →
      (∑ p∈E, lowAmplitude p*lowAmplitude (d-p)) ≤
        (4114*((2*H+1:ℕ):ℝ)*CentralSelberg.singular d/(Real.log (2*H+1:ℕ))^2)*
          (4*(Real.log M)^2/(d:ℝ)) := by
  obtain ⟨H₀,hs⟩ := LiLiuSignedShiftSieve.signed_prime_pairs
  refine ⟨H₀,?_⟩
  intro d H M h₀ _hH hd he E hE
  let b := d/2-H
  have hsub : E ⊆ (Ico b (b+(2*H+1))).filter (fun p : ℕ => p.Prime ∧ (d-p).Prime) := by
    intro p hp
    obtain ⟨h₁,h₂,hp',_,_,hk,hl,_,_⟩ := hE p hp
    exact mem_filter.mpr ⟨mem_Ico.mpr (by dsimp only [b]; omega),h₁,h₂⟩
  have hcard := (Nat.cast_le.mpr (card_le_card hsub) : (E.card:ℝ)≤_).trans (hs _ h₀ d b hd he).2
  calc
    _ ≤ ∑ _p∈E, 4*(Real.log M)^2/(d:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h₁,h₂,_,h₃,h₄,_,_,h₅,h₆⟩ := hE p hp
      exact comparable_amplitude hd h₁.pos h₂.pos h₃ h₄ h₅ h₆
    _ = (E.card:ℝ)*(4*(Real.log M)^2/d) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_diagonal_cell

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

noncomputable section
open Finset Complex

namespace LiLiuRemoteSelberg

def heightMean (d : ℝ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0, x => f x
  | m+1, x => (heightMean d f m x + heightMean d f m (x+d))/2

theorem heightMean_exp_sum {ι : Type*} (S : Finset ι) (A : ι → ℂ) (u : ι → ℝ)
    (d : ℝ) (m : ℕ) :
    heightMean d (fun x => ∑ e ∈ S, A e * Complex.exp (I * ((u e*x : ℝ) : ℂ))) m 0 =
      ∑ e ∈ S, A e * ((1+Complex.exp (I * ((u e*d : ℝ) : ℂ)))/2)^m := by
  let phase (e : ι) (x : ℝ) := Complex.exp (I * ((u e*x : ℝ) : ℂ))
  have hphase (e : ι) (x : ℝ) : phase e (x+d) = phase e x * phase e d := by
    simp only [phase, mul_add, Complex.ofReal_add, Complex.exp_add]
  have h (k : ℕ) (x : ℝ) :
      heightMean d (fun y => ∑ e ∈ S, A e * phase e y) k x =
        ∑ e ∈ S, A e * phase e x * ((1+phase e d)/2)^k := by
    induction k generalizing x with
    | zero => simp [heightMean]
    | succ k ih =>
      rw [heightMean, ih, ih, ←sum_add_distrib, Finset.sum_div]
      apply sum_congr rfl
      intro e _
      rw [hphase, pow_succ]
      ring
  simpa [phase] using h m 0

theorem exists_heightMean_sample (d : ℝ) (f : ℝ → ℂ) (m : ℕ) :
    ∃ n : ℕ, n ≤ m ∧ (heightMean d f m 0).re ≤ (f ((n : ℝ)*d)).re := by
  have sample (k : ℕ) (x : ℝ) :
      ∃ n : ℕ, n ≤ k ∧ (heightMean d f k x).re ≤ (f (x+(n : ℝ)*d)).re := by
    induction k generalizing x with
    | zero => exact ⟨0,le_rfl,by simp [heightMean]⟩
    | succ k ih =>
      have hav : (heightMean d f (k+1) x).re =
          ((heightMean d f k x).re + (heightMean d f k (x+d)).re)/2 := by
        simp [heightMean]
      by_cases hle : (heightMean d f k (x+d)).re ≤ (heightMean d f k x).re
      · obtain ⟨n, hn, hs⟩ := ih x
        exact ⟨n, Nat.le_succ_of_le hn, by linarith only [hav, hle, hs]⟩
      · obtain ⟨n, hn, hs⟩ := ih (x+d)
        refine ⟨n+1, Nat.succ_le_succ hn, ?_⟩
        have harg : x + ((n+1 : ℕ) : ℝ)*d = (x+d)+(n : ℝ)*d := by push_cast; ring
        rw [harg]
        linarith only [hav, lt_of_not_ge hle, hs]
  simpa only [zero_add] using sample m 0

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.heightMean_exp_sum
#print axioms LiLiuRemoteSelberg.exists_heightMean_sample

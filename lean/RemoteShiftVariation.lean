import Mathlib

open Finset

namespace LiLiuRemoteSelberg

/-- The right endpoint of an earlier window lies strictly before the next left endpoint. -/
theorem shift_windows_separated {N p i j : ℕ} (hshort : 2*p < N) (hij : i < j) :
    i*N+p < j*N-p := by
  have hscale := Nat.mul_le_mul_right N (show i+1 ≤ j from hij)
  rw [Nat.add_mul,one_mul] at hscale
  omega

theorem shift_window_variation_mono {N p : ℕ} (hshort : 2*p < N) (f : ℕ → ℝ)
    (hf : Monotone f) (hf01 : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (J : ℕ) :
    (∑ j ∈ Icc 1 J, |f (j*N+p)-f (j*N-p)|) ≤ 1 := by
  have hprefix (k : ℕ) : (∑ j ∈ Icc 1 k, |f (j*N+p)-f (j*N-p)|) ≤ f (k*N+p) := by
    induction k with
    | zero => simpa using (hf01 p).1
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hgap := hf (shift_windows_separated hshort (Nat.lt_succ_self k)).le
      have hlocal : (k+1)*N-p ≤ (k+1)*N+p := by omega
      rw [abs_of_nonneg (sub_nonneg.mpr (hf hlocal))]
      linarith only [ih,hgap]
  exact (hprefix J).trans (hf01 _).2

theorem shift_window_variation_anti {N p : ℕ} (hshort : 2*p < N) (f : ℕ → ℝ)
    (hf : Antitone f) (hf01 : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (J : ℕ) :
    (∑ j ∈ Icc 1 J, |f (j*N+p)-f (j*N-p)|) ≤ 1 := by
  let g (n : ℕ) := 1-f n
  have hg : Monotone g := fun _ _ h => sub_le_sub_left (hf h) 1
  have hg01 : ∀ n, 0 ≤ g n ∧ g n ≤ 1 := fun n =>
    ⟨sub_nonneg.mpr (hf01 n).2, sub_le_self _ (hf01 n).1⟩
  have h := shift_window_variation_mono hshort g hg hg01 J
  have hd (a b : ℕ) : |g a-g b| = |f a-f b| := by
    rw [show g a-g b = f b-f a by dsimp [g]; ring,abs_sub_comm]
  simpa only [hd] using h

theorem shift_window_variation_le_two {N p : ℕ} (hshort : 2*p < N) (lo hi : ℕ → ℝ)
    (hlo : Monotone lo) (hhi : Antitone hi)
    (hlo01 : ∀ n, 0 ≤ lo n ∧ lo n ≤ 1) (hhi01 : ∀ n, 0 ≤ hi n ∧ hi n ≤ 1) (J : ℕ) :
    (∑ j ∈ Icc 1 J, |lo (j*N+p)*hi (j*N+p)-lo (j*N-p)*hi (j*N-p)|) ≤ 2 := by
  have hdiff (a b : ℕ) : |lo a*hi a-lo b*hi b| ≤ |lo a-lo b| + |hi a-hi b| := by
    calc
      _ = |(lo a-lo b)*hi a + lo b*(hi a-hi b)| := by congr 1; ring
      _ ≤ |(lo a-lo b)*hi a| + |lo b*(hi a-hi b)| := abs_add_le .. 
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (hhi01 a).1,abs_of_nonneg (hlo01 b).1]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hhi01 a).2)
          (mul_le_of_le_one_left (abs_nonneg _) (hlo01 b).2)
  calc
    _ ≤ ∑ j ∈ Icc 1 J, (|lo (j*N+p)-lo (j*N-p)| + |hi (j*N+p)-hi (j*N-p)|) :=
      sum_le_sum fun _ _ => hdiff _ _
    _ ≤ 1+1 := by
      rw [sum_add_distrib]
      exact add_le_add (shift_window_variation_mono hshort lo hlo hlo01 J)
        (shift_window_variation_anti hshort hi hhi hhi01 J)
    _ = _ := by norm_num

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shift_windows_separated
#print axioms LiLiuRemoteSelberg.shift_window_variation_mono
#print axioms LiLiuRemoteSelberg.shift_window_variation_anti
#print axioms LiLiuRemoteSelberg.shift_window_variation_le_two

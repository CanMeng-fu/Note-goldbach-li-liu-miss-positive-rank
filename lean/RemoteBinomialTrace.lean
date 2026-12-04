import RemoteBinomialHeight

noncomputable section
open Finset Complex

namespace LiLiuRemoteSelberg

theorem heightMean_finset_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℂ)
    (d : ℝ) (m : ℕ) (x : ℝ) :
    heightMean d (fun t => ∑ i ∈ I, f i t) m x = ∑ i ∈ I, heightMean d (f i) m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [heightMean, ih, ih, ← Finset.sum_add_distrib, Finset.sum_div]
    rfl

theorem exists_heightMean_trace_sample {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℂ)
    (b : ι → ℝ) (d : ℝ) (m : ℕ) (hb : ∀ i ∈ I, ‖heightMean d (f i) m 0‖ ≤ b i) :
    ∃ n : ℕ, n ≤ m ∧ -(∑ i ∈ I, b i) ≤ ∑ i ∈ I, (f i ((n : ℝ) * d)).re := by
  obtain ⟨n, hn, hs⟩ := exists_heightMean_sample d (fun t => ∑ i ∈ I, f i t) m
  rw [heightMean_finset_sum, Complex.re_sum, Complex.re_sum] at hs
  refine ⟨n, hn, le_trans ?_ hs⟩
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i hi => (abs_le.mp ((Complex.abs_re_le_norm _).trans (hb i hi))).1

theorem heightMean_re_perturbation_le (d : ℝ) (f g : ℝ → ℂ) (m : ℕ) (a : ℝ)
    (h : ∀ n : ℕ, n ≤ m → |(f ((n : ℝ) * d) - g ((n : ℝ) * d)).re| ≤ a) :
    |(heightMean d f m 0 - heightMean d g m 0).re| ≤ a := by
  have estimate (k : ℕ) (x : ℝ)
      (hx : ∀ n : ℕ, n ≤ k → |(f (x + (n : ℝ)*d) - g (x + (n : ℝ)*d)).re| ≤ a) :
      |(heightMean d f k x - heightMean d g k x).re| ≤ a := by
    induction k generalizing x with
    | zero => simpa [heightMean] using hx 0 le_rfl
    | succ k ih =>
      have hleft := ih x (fun n hn => hx n (Nat.le_succ_of_le hn))
      have hright := ih (x+d) fun n hn => by
        have harg : x + ((n+1 : ℕ) : ℝ)*d = (x+d) + (n : ℝ)*d := by push_cast; ring
        simpa only [harg] using hx (n+1) (Nat.succ_le_succ hn)
      simp only [Complex.sub_re] at hleft hright
      obtain ⟨h₁, h₂⟩ := abs_le.mp hleft
      obtain ⟨h₃, h₄⟩ := abs_le.mp hright
      rw [abs_le]
      simp [heightMean]
      constructor <;> linarith
  exact estimate m 0 (by simpa only [zero_add] using h)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.heightMean_finset_sum
#print axioms LiLiuRemoteSelberg.exists_heightMean_trace_sample
#print axioms LiLiuRemoteSelberg.heightMean_re_perturbation_le

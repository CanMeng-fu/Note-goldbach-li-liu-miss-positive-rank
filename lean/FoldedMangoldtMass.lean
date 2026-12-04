import DilationShellMass

namespace LiLiuPositiveRank

open ConditionalGoldbach Finset

/-- The squared arithmetic coefficient at a positive distance in grid layers. -/
noncomputable def foldedMangoldtWeight (N n : ℕ) : ℝ :=
  mangoldt n ^ 2 / ((N : ℝ) * ((max 1 (n/N) : ℕ) : ℝ)^2)

private theorem foldedMangoldtWeight_nonneg (N n : ℕ) : 0 ≤ foldedMangoldtWeight N n := by
  unfold foldedMangoldtWeight
  positivity

/-- Chebyshev's linear upper bound pays for one Mangoldt factor in each
dyadic shell. The remaining logarithm costs at most `(s + 2) * log N`. -/
theorem foldedMangoldt_dyadic_shell {N : ℕ} (hN : 2 ≤ N) (s : ℕ) :
    ∑ n ∈ Ico (2^s*N) (2^(s+1)*N), foldedMangoldtWeight N n ≤
      (2*(Real.log 4+4)*Real.log N) * ((s : ℝ)+2)/(2:ℝ)^s := by
  have hn : 0 < N := by omega
  have nr : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have cp : 0 ≤ 2*(Real.log 4+4) := by positivity
  let S := Ico (2^s*N) (2^(s+1)*N)
  have hS (n) (hnS : n ∈ S) := mem_Ico.mp hnS
  have hi (n) (hnS : n ∈ S) : n ≤ 2^(s+1)*N := (hS n hnS).2.le
  have hsum := LiLiuDilationShell.one_shift_shell_mass hn
    (show 0 < 2^(s+1)*N by positivity) (s := (2:ℝ)^s) (B := 1)
    (by positivity) (by norm_num) S (fun n => n) (fun _ => 1)
    (fun n hm => (div_le_iff₀ nr).mpr (by
      have e : (n:ℝ) ≤ (2:ℝ)^(s+1)*N := by exact_mod_cast hi n hm
      simpa only [pow_succ, mul_comm ((2:ℝ)^s) 2] using e)) hi (by simp)
  simp only [one_mul, ← sq, abs_sq, mul_one] at hsum
  have hlog : Real.log ((2^(s+1)*N : ℕ) : ℝ) ≤ ((s : ℝ)+2)*Real.log N := by
    push_cast
    rw [Real.log_mul (by positivity) nr.ne', Real.log_pow]
    have two : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left two (by positivity : 0 ≤ (s:ℝ)+1)]
  change (∑ n ∈ S, _) ≤ _
  calc
    _ ≤ ∑ n ∈ S, mangoldt n ^ 2 / ((N:ℝ) * ((2:ℝ)^s)^2) := by
      apply sum_le_sum
      intro n hm
      have hq : (2:ℕ)^s ≤ max 1 (n/N) :=
        ((Nat.le_div_iff_mul_le hn).mpr (hS n hm).1).trans (le_max_right ..)
      have hq' : (2:ℝ)^s ≤ ((max 1 (n/N) : ℕ) : ℝ) := by exact_mod_cast hq
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' 2) nr.le
    _ = ((∑ n ∈ S, mangoldt n ^ 2)/(N:ℝ)) / ((2:ℝ)^s)^2 := by
      rw [← sum_div, div_div]
    _ ≤ (2*(Real.log 4+4)*(2:ℝ)^s*Real.log ((2^(s+1)*N : ℕ) : ℝ)) / ((2:ℝ)^s)^2 :=
      div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ ≤ (2*(Real.log 4+4)*(2:ℝ)^s*(((s:ℝ)+2)*Real.log N)) / ((2:ℝ)^s)^2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (mul_nonneg cp (by positivity))) (sq_nonneg _)
    _ = _ := by field_simp

/-- The total squared Mangoldt weight of all remote layers, uniformly in the
number of layers. The cutoff `M` can in particular be `d*N`. -/
theorem foldedMangoldt_mass_le {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    ∑ n ∈ Ico N M, foldedMangoldtWeight N n ≤ 12*(Real.log 4+4)*Real.log N := by
  let A := 2*(Real.log 4+4)*Real.log N
  have la : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have prefixBound (s : ℕ) :
      ∑ n ∈ Ico N (2^s*N), foldedMangoldtWeight N n ≤
        A*(6-(2*(s:ℝ)+6)/(2:ℝ)^s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have lower : N ≤ 2^s*N := Nat.le_mul_of_pos_left _ (by positivity)
      have upper : 2^s*N ≤ 2^(s+1)*N := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [← sum_Ico_consecutive _ lower upper]
      calc
        _ ≤ A*(6-(2*(s:ℝ)+6)/(2:ℝ)^s) + A*((s:ℝ)+2)/(2:ℝ)^s :=
          add_le_add ih (foldedMangoldt_dyadic_shell hN s)
        _ = _ := by push_cast; rw [pow_succ]; field_simp; ring
  have cut : M ≤ 2^M*N := M.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ (by omega))
  calc
    _ ≤ ∑ n ∈ Ico N (2^M*N), foldedMangoldtWeight N n :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right cut)
        (fun n _ _ => foldedMangoldtWeight_nonneg N n)
    _ ≤ _ := (prefixBound M).trans (by
      calc
        _ ≤ A*6 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) ap
        _ = _ := by dsimp [A]; ring)

#print axioms foldedMangoldt_mass_le

end LiLiuPositiveRank

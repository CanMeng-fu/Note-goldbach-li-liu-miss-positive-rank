import ConditionalGoldbach.Proofs.SpectralDiagonalBound

open ConditionalGoldbach Finset

namespace LiLiuRemoteSelberg

/-- Discrete partial summation of Chebyshev's prefix bound against the inverse square root. -/
theorem mangoldt_sqrt_prefix_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ n ∈ Icc 1 M, mangoldt n / Real.sqrt n) ≤ 2*(Real.log 4+4)*Real.sqrt M := by
  let C := Real.log 4+4
  let P (m : ℕ) := ∑ n ∈ Icc 1 m, mangoldt n
  let T (m : ℕ) := ∑ n ∈ Icc 1 m, mangoldt n / Real.sqrt n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP (m : ℕ) : P m ≤ C*m := by
    rw [show P m = Chebyshev.psi m from mangoldt_partialSum_eq_psi m]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg m)
  have hbudget (m : ℕ) (hm : 1 ≤ m) : T m - P m / Real.sqrt m ≤ C*Real.sqrt m := by
    induction m, hm using Nat.le_induction with
    | base => simpa [T,P] using hC
    | succ m hm ih =>
      let x := Real.sqrt (m:ℝ)
      let y := Real.sqrt ((m+1:ℕ):ℝ)
      have hx : 0 < x := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
      have hy : 0 < y := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
      have hxy : x ≤ y := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hx2 : x^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
      have hdiff : 0 ≤ 1/x-1/y := sub_nonneg.mpr (one_div_le_one_div_of_le hx hxy)
      have hterm : (m:ℝ)*(1/x-1/y) ≤ y-x := calc
        _ = (x/y)*(y-x) := by rw [←hx2]; field_simp
        _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr hxy) ((div_le_one hy).mpr hxy)
      have hchange : P m*(1/x-1/y) ≤ C*(y-x) := calc
        _ ≤ (C*m)*(1/x-1/y) := mul_le_mul_of_nonneg_right (hP m) hdiff
        _ = C*((m:ℝ)*(1/x-1/y)) := mul_assoc ..
        _ ≤ _ := mul_le_mul_of_nonneg_left hterm hC
      have hp : P (m+1) = P m+mangoldt (m+1) := sum_Icc_succ_top (by omega) _
      have ht : T (m+1) = T m+mangoldt (m+1)/y := sum_Icc_succ_top (by omega) _
      change T m-P m/x ≤ C*x at ih
      change T (m+1)-P (m+1)/y ≤ C*y
      rw [hp,ht,add_div]
      simp only [mul_sub, mul_one_div] at hchange
      linarith only [ih,hchange]
  have hx : 0 < Real.sqrt (M:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have ht : P M / Real.sqrt M ≤ C*Real.sqrt M := by
    apply (div_le_iff₀ hx).mpr
    simpa only [mul_assoc,←sq,Real.sq_sqrt (Nat.cast_nonneg M)] using hP M
  change T M ≤ 2*C*Real.sqrt M
  linarith only [hbudget M hM,ht]

theorem exists_mangoldt_sqrt_prefix_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Icc 1 M, mangoldt n / Real.sqrt n) ≤ C*Real.sqrt M :=
  ⟨2*(Real.log 4+4), by positivity, mangoldt_sqrt_prefix_le⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.mangoldt_sqrt_prefix_le
#print axioms LiLiuRemoteSelberg.exists_mangoldt_sqrt_prefix_bound

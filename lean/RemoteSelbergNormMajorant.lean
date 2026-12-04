import RemoteRieszCharacterGram

noncomputable section
open ConditionalGoldbach Finset

namespace LiLiuRemoteReflection

/-- A pointwise bound with an independent reference sample transfers to the
normalized Euclidean norm over all odd characters. -/
theorem oddSample_error_of_anchor {N : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (g p v : Character N → ℂ) {A H e : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (he' : 0 ≤ e)
    (herr : ∀ χ ∈ oddCharacters N, ‖g χ-p χ‖ ≤ A*(‖v χ‖+H)+e) :
    ‖oddSample g-oddSample p‖ ≤ A*(‖oddSample v‖+H)+e := by
  let c := A*H+e
  have hc : 0 ≤ c := add_nonneg (mul_nonneg hA hH) he'
  let m : Character N → ℂ := fun χ => (‖v χ‖ : ℂ)
  let envelope : Character N → ℂ := fun χ => ((A*‖v χ‖+c:ℝ):ℂ)
  have hm : ‖oddSample m‖ = ‖oddSample v‖ := by
    have hs : ‖oddSample m‖^2 = ‖oddSample v‖^2 := by
      simp [oddSample_norm_sq, m, Complex.norm_real]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  have hdiff : oddSample g-oddSample p = oddSample (fun χ => g χ-p χ) := by
    ext χ
    change _ * g χ.val - _ * p χ.val = _ * (g χ.val-p χ.val)
    ring
  have henv : oddSample envelope =
      (A:ℂ) • oddSample m + oddSample (fun _ : Character N => (c:ℂ)) := by
    ext χ
    change _ * (↑(A*‖v χ.val‖+c):ℂ) = (A:ℂ) * (_ * (‖v χ.val‖:ℂ)) + _ * (c:ℂ)
    push_cast
    ring
  calc
    _ = ‖oddSample (fun χ => g χ-p χ)‖ := congrArg norm hdiff
    _ ≤ ‖oddSample envelope‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [oddSample_norm_sq,oddSample_norm_sq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro χ hχ
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [show ‖envelope χ‖ = A*‖v χ‖+c by
        simp only [envelope,Complex.norm_real,
          Real.norm_of_nonneg (add_nonneg (mul_nonneg hA (norm_nonneg (v χ))) hc)]]
      dsimp [c]
      linarith only [herr χ hχ]
    _ ≤ A*‖oddSample v‖+c := by
      rw [henv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hA,hm]
      · exact oddSample_norm_le he hN _ (fun _ _ => (Complex.norm_real c).le.trans_eq
          (Real.norm_of_nonneg hc))
    _ = _ := by dsimp [c]; ring

end LiLiuRemoteReflection

#print axioms LiLiuRemoteReflection.oddSample_error_of_anchor

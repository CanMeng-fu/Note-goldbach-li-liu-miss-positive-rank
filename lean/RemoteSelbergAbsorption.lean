import RemoteRieszCharacterGram

noncomputable section
open ConditionalGoldbach Finset

namespace LiLiuRemoteReflection

private theorem oddSample_norm_mono {N : ℕ} [NeZero N] (f g : Character N → ℂ)
    (h : ∀ χ ∈ oddCharacters N, ‖f χ‖ ≤ ‖g χ‖) : ‖oddSample f‖ ≤ ‖oddSample g‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [oddSample_norm_sq,oddSample_norm_sq]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun χ hχ => pow_le_pow_left₀ (norm_nonneg _) (h χ hχ) 2) (by positivity)

/-- A pointwise relative error gives both the norm and the error bounds in
the normalized odd-character sample space. -/
theorem oddSample_relative_absorption {N : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (g p : Character N → ℂ) {a H e : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hH : 0 ≤ H) (he' : 0 ≤ e)
    (herr : ∀ χ ∈ oddCharacters N, ‖g χ - p χ‖ ≤ a*(‖g χ‖+H)+e) :
    ‖oddSample g‖ ≤ (‖oddSample p‖+a*H+e)/(1-a) ∧
    ‖oddSample g - oddSample p‖ ≤ (a*(‖oddSample p‖+H)+e)/(1-a) := by
  let c := a*H+e
  have hc : 0 ≤ c := add_nonneg (mul_nonneg ha hH) he'
  let m : Character N → ℂ := fun χ => ((‖g χ‖:ℝ):ℂ)
  let envelope : Character N → ℂ := fun χ => ((a*‖g χ‖+c:ℝ):ℂ)
  have hm : ‖oddSample m‖ = ‖oddSample g‖ := by
    apply le_antisymm <;> apply oddSample_norm_mono <;>
      intro χ _ <;> simp [m,Complex.norm_real]
  have hdiff : oddSample g - oddSample p = oddSample (fun χ => g χ-p χ) := by
    ext χ
    change _ * g χ.val - _ * p χ.val = _ * (g χ.val-p χ.val)
    ring
  have henv : oddSample envelope = (a:ℂ) • oddSample m + oddSample (fun _ : Character N => (c:ℂ)) := by
    ext χ
    change _ * (↑(a*‖g χ.val‖+c):ℂ) = (a:ℂ) * (_ * (‖g χ.val‖:ℂ)) + _ * (c:ℂ)
    push_cast
    ring
  have heBound : ‖oddSample g - oddSample p‖ ≤ a*‖oddSample g‖ + c := calc
    _ = ‖oddSample (fun χ => g χ-p χ)‖ := congrArg norm hdiff
    _ ≤ ‖oddSample envelope‖ := by
      apply oddSample_norm_mono
      intro χ hχ
      have hv := add_nonneg (mul_nonneg ha (norm_nonneg (g χ))) hc
      rw [show ‖envelope χ‖ = a*‖g χ‖+c by
        simp only [envelope,Complex.norm_real,Real.norm_of_nonneg hv]]
      dsimp only [c]
      linarith only [herr χ hχ]
    _ ≤ _ := by
      rw [henv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha,hm]
      · exact oddSample_norm_le he hN _ (fun _ _ => (Complex.norm_real c).le.trans_eq
          (Real.norm_of_nonneg hc))
  have htri : ‖oddSample g‖ ≤ ‖oddSample g-oddSample p‖ + ‖oddSample p‖ := by
    simpa only [sub_add_cancel] using norm_add_le (oddSample g-oddSample p) (oddSample p)
  have hden := sub_pos.mpr ha1
  dsimp only [c] at heBound
  constructor
  · apply (le_div_iff₀ hden).mpr
    linarith only [heBound,htri]
  · apply (le_div_iff₀ hden).mpr
    nlinarith only [heBound,mul_le_mul_of_nonneg_left htri ha]

end LiLiuRemoteReflection

#print axioms LiLiuRemoteReflection.oddSample_relative_absorption

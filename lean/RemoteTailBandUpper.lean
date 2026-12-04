import RemoteTailBandIntegral

noncomputable section

open Complex Finset MeasureTheory
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- A band of length `a` is covered by `⌈a*c⌉₊` periods of length `1/c`. -/
theorem tailBandIntegral_upper {r : ℕ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (z : EuclideanSpace ℂ (Fin r)) :
    (∑ i, ∑ j, z i * conj (z j) * tailBandIntegral a c i j).re ≤
      (2*a/c * (⌈a*c⌉₊ : ℝ) * Real.exp (-2*c*a)) * ‖z‖^2 := by
  rw [tailBandIntegral_synthesis, EuclideanSpace.norm_sq_eq]
  let h := 1/c
  let F (u : ℝ) := ∑ i : Fin r, z i *
    Complex.exp (-2*(Real.pi:ℂ)*I*(i.val:ℂ)*u/(h:ℂ))
  let E := ∑ i : Fin r, ‖z i‖^2
  have hh : 0 < h := one_div_pos.mpr hc
  have hF : Continuous F := by unfold F; fun_prop
  have period (b : ℝ) : (∫ u in b..b+h, ‖F u‖^2) = h*E := by
    simpa [F,E] using LiLiuRemotePeriod.integral_period_gram univ
      (fun i : Fin r => (i.val : ℤ)) (by
        intro i j hij
        change (i.val : ℤ) = (j.val : ℤ) at hij
        exact Fin.ext (by exact_mod_cast hij)) (fun i => z i) b h hh
  have periods (n : ℕ) : (∫ u in a..a+(n:ℝ)*h, ‖F u‖^2) = (n:ℝ)*h*E := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hend : a + ((n+1:ℕ):ℝ)*h = (a+(n:ℝ)*h)+h := by push_cast; ring
      calc
        _ = (∫ u in a..a+(n:ℝ)*h, ‖F u‖^2) +
            (∫ u in (a+(n:ℝ)*h)..(a+(n:ℝ)*h)+h, ‖F u‖^2) := by
          rw [hend]
          exact (intervalIntegral.integral_add_adjacent_intervals (f := fun u => ‖F u‖^2)
            ((hF.norm.pow 2).intervalIntegrable ..) ((hF.norm.pow 2).intervalIntegrable ..)).symm
        _ = _ := by rw [ih, period]; push_cast; ring
  let m := ⌈a*c⌉₊
  have hcover : 2*a ≤ a+(m:ℝ)*h := by
    have hceil : a*c ≤ (m:ℝ) := Nat.le_ceil _
    have hlen := (le_div_iff₀ hc).mpr hceil
    dsimp only [h]
    linarith only [show a ≤ (m:ℝ)*(1/c) by simpa [div_eq_mul_inv] using hlen]
  let weight := 2*a*Real.exp (-2*c*a)
  have hw : 0 ≤ weight := by dsimp [weight]; positivity
  calc
    _ ≤ ∫ u in a..(2*a), weight*‖F u‖^2 := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((show Continuous (fun u : ℝ => (u*Real.exp (-2*c*u))*‖F u‖^2)
          by fun_prop).intervalIntegrable ..)
        ((continuous_const.mul (hF.norm.pow 2)).intervalIntegrable ..)
      intro u hu
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul hu.2 _ (Real.exp_pos _).le (by linarith)
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hu.1 hc.le]
    _ = weight * (∫ u in a..(2*a), ‖F u‖^2) := intervalIntegral.integral_const_mul ..
    _ ≤ weight * (∫ u in a..a+(m:ℝ)*h, ‖F u‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hw
      exact intervalIntegral.integral_mono_interval le_rfl (by linarith) hcover
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hF.norm.pow 2).intervalIntegrable ..)
    _ = _ := by rw [periods]; dsimp [weight,m,h,E]; ring

theorem exists_tailBandIntegral_upper {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (z : EuclideanSpace ℂ (Fin r)),
      (∑ i, ∑ j, z i * conj (z j) * tailBandIntegral a c i j).re ≤ C * ‖z‖^2 := by
  refine ⟨_, ?_, fun _ z => tailBandIntegral_upper ha hc z⟩
  have hceil := (mul_pos ha hc).trans_le (Nat.le_ceil (a*c))
  positivity

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.tailBandIntegral_upper
#print axioms LiLiuRemoteSelberg.exists_tailBandIntegral_upper

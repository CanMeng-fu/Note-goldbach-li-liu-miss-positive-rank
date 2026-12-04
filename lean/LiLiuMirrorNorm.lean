import LiLiuMirrorDerivative
import LiLiuCentralRank

namespace LiLiuPositiveRank

open MeasureTheory Filter
open scoped Topology

attribute [local fun_prop] mirror_smooth

/-- Reciprocal of the frozen Hardy density at physical coordinate u. -/
noncomputable def physicalWeight (N : ℕ) (u : ℝ) : ℝ :=
  1 / (Real.exp (2 * (1 / Real.log N) * (-Real.log (N * u))) +
       Real.exp (2 * (1/8 : ℝ) * (-Real.log (N * u))))

noncomputable def physicalEnergy (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ u : ℝ, physicalWeight N u * (f u / 2 - u * deriv f u)^2) / (2 * Real.pi)

theorem physicalWeight_le_exp_two {N : ℕ} (hN : 1 < N) {u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) : physicalWeight N u ≤ Real.exp 2 := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hl := Real.log_pos hn
  have hlog : Real.log ((N : ℝ)*u) ≤ Real.log N := by
    apply Real.log_le_log (by positivity)
    simpa using mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hcoeff : 2 * (1 / Real.log N) * Real.log (N * u) ≤ 2 := by
    calc
      _ ≤ 2 * (1 / Real.log N) * Real.log N := by gcongr
      _ = 2 := by field_simp
  calc
    physicalWeight N u ≤ 1 / Real.exp (2 * (1 / Real.log N) * (-Real.log (N * u))) :=
      one_div_le_one_div_of_le (Real.exp_pos _) (le_add_of_nonneg_right (Real.exp_nonneg _))
    _ = Real.exp (2 * (1 / Real.log N) * Real.log (N * u)) := by
      rw [mul_neg, Real.exp_neg]
      simp
    _ ≤ _ := Real.exp_le_exp.mpr hcoeff

theorem mirrorTest_smooth {r : ℕ} (a : Fin (2*r) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mirrorTest r a) := by
  unfold mirrorTest mirrorBump mirrorCell
  fun_prop (disch := first | exact mirror_smooth | positivity)

theorem mirrorTest_compact {r : ℕ} (hr : 0 < r) (a : Fin (2*r) → ℝ) :
    HasCompactSupport (mirrorTest r a) :=
  HasCompactSupport.intro isCompact_Icc (fun _ hu => mirrorTest_eq_zero_of_outside hr a hu)

theorem mirrorTest_deriv_off {r : ℕ} (hr : 0 < r) (a : Fin (2*r) → ℝ)
    {u : ℝ} (hu : u ∉ Set.Icc (3/8 : ℝ) (5/8)) : deriv (mirrorTest r a) u = 0 := by
  have hh : mirrorTest r a =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with v hv
    exact mirrorTest_eq_zero_of_outside hr a hv
  simpa using hh.deriv_eq

/-- The physical Hardy norm budget with the exact frozen constants. -/
theorem mirrorTest_physicalEnergy_le {N r : ℕ} (hN : 1 < N) (hr : 0 < r)
    (a : Fin (2*r) → ℝ) (ha : (∑ i, a i ^ 2) = 1) :
    physicalEnergy N (mirrorTest r a) ≤ Real.exp 2 / (2 * Real.pi) *
      (1 + 256 * (r : ℝ)^2 * (∫ v : ℝ, deriv mirrorProfile v ^ 2) /
        (∫ v : ℝ, mirrorProfile v ^ 2)) := by
  let f := mirrorTest r a
  have hc := mirrorTest_compact hr a
  have hs := mirrorTest_smooth a
  have hi : Integrable (fun u => f u ^ 2) := (hs.continuous.pow 2).integrable_of_hasCompactSupport
    (by simpa [sq] using (hc.mul_right (f' := f)))
  have hdi : Integrable (fun u => deriv f u ^ 2) :=
    ((hs.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using (hc.deriv.mul_right (f' := deriv f)))
  have hdom (u : ℝ) : physicalWeight N u * (f u/2 - u * deriv f u)^2 ≤
      Real.exp 2 * (f u^2 + deriv f u^2) := by
    by_cases hu : u ∈ Set.Icc (3/8 : ℝ) (5/8)
    · obtain ⟨hl, hh⟩ := hu
      apply (mul_le_mul_of_nonneg_right (physicalWeight_le_exp_two hN (by linarith) (by linarith))
        (sq_nonneg _)).trans
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hu2 : 2 * u^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 5/8+u by linarith)]
      have hb := mul_le_mul_of_nonneg_right hu2 (sq_nonneg (deriv f u))
      nlinarith [sq_nonneg (f u / 2 + u * deriv f u), sq_nonneg (f u)]
    · have hz : f u = 0 := mirrorTest_eq_zero_of_outside hr a hu
      have hd : deriv f u = 0 := mirrorTest_deriv_off hr a hu
      simp [hz, hd]
  have hmono := integral_mono_of_nonneg
    (f := fun u : ℝ => physicalWeight N u * (f u / 2 - u * deriv f u)^2)
    (Eventually.of_forall (fun u => mul_nonneg (by unfold physicalWeight; positivity) (sq_nonneg _)))
    ((hi.add hdi).const_mul (Real.exp 2)) (Eventually.of_forall hdom)
  simp only [integral_const_mul, Pi.add_apply, integral_add hi hdi] at hmono
  change (∫ u : ℝ, _) ≤ Real.exp 2 * ((∫ u : ℝ, mirrorTest r a u ^ 2) +
    ∫ u : ℝ, deriv (mirrorTest r a) u ^ 2) at hmono
  rw [mirrorTest_mass hr, mirrorTest_deriv_energy hr, ha, mul_one] at hmono
  unfold physicalEnergy
  apply (div_le_div_of_nonneg_right hmono (by positivity : 0 ≤ 2 * Real.pi)).trans_eq
  ring

end LiLiuPositiveRank

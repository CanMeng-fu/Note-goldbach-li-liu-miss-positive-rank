import RemoteDiagonalLoss
import RemoteGainDecay

noncomputable section
open ConditionalGoldbach Filter Complex Finset
open scoped Topology

namespace LiLiuRemoteSelberg

/-- With a fixed cutoff exponent greater than four, diagonal smoothing costs
an arbitrarily small fraction of the frozen gain at large strip parameters. -/
theorem eventually_preset_diagonal_loss {D θ η : ℝ} (hD : 4 < D)
    (hθ : 0 < θ) (hη : 0 < η) :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (t : Fin r → ℝ),
      let s (j : Fin r) := line (c / Real.log N) (t j)
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W) : ℝ) ≤ (r : ℝ) * θ ∧
        ∀ z ∈ W, |analyticDiagonal N s z - finiteDiagonal N (Real.exp (D * Real.log N)) s z| ≤
          η * modelGain c * (Real.log N)^2 * ‖z‖^2 := by
  let C : ℝ := 8 * (Real.log 4 + 4)
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have hdec := eventually_exp_le_modelGain (b := D / 2) (by linarith) hC (mul_pos hη hθ)
  filter_upwards [hdec, eventually_ge_atTop (1 : ℝ)] with c hdec hc1
  have hc : 0 < c := zero_lt_one.trans_le hc1
  let E := η * modelGain c
  have hE : 0 < E := mul_pos hη (modelGain_pos hc)
  have hscale : Real.exp (-D*c/2) * (C/c^2) ≤ E*θ := by
    have hc2 : 1 ≤ c^2 := by nlinarith [sq_nonneg (c-1)]
    calc
      _ ≤ Real.exp (-D*c/2) * C :=
        mul_le_mul_of_nonneg_left (div_le_self hC.le hc2) (Real.exp_pos _).le
      _ = C * Real.exp (-(D/2)*c) := by rw [show -D*c/2 = -(D/2)*c by ring, mul_comm]
      _ ≤ (η * θ) * modelGain c := hdec
      _ = E * θ := by dsimp [E]; ring
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (max c 1)] with N hL
  intro r t s
  let L := Real.log (N : ℝ)
  let σ := c/L
  let X := Real.exp (D*L)
  have hD1 : 1 ≤ D := by linarith
  have hLc : c ≤ L := (le_max_left ..).trans hL
  have hL1 : 1 ≤ L := (le_max_right ..).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hσ : 0 < σ := div_pos hc hLp
  have hσ1 : σ ≤ 1 := (div_le_one hLp).mpr hLc
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hLp)
  let w := diagonalTailTerm N X σ
  let v (a : ℕ) (j : Fin r) : ℂ := ((a+1 : ℕ) : ℂ)^(-I*(t j : ℂ))
  have hw := diagonalTailTerm_nonneg N hX σ
  have hv (a : ℕ) (j : Fin r) : ‖v a j‖ ≤ 1 := by
    dsimp only [v]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos a)]
    simp
  have hmass : ∑' a, w a ≤ (E*θ)*L^2 := by
    apply (diagonalTailMass_le N hD1 hL1 hc).trans
    have hnum : 1+σ/2 ≤ 2 := by linarith
    calc
      _ ≤ Real.exp (-D*c/2)*2*(Real.log 4+4)/(σ/2)^2 := by gcongr
      _ = (Real.exp (-D*c/2)*(C/c^2))*L^2 := by dsimp [σ,C]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (sq_nonneg L)
  have hτ : 0 < E*L^2 := mul_pos hE (sq_pos_of_pos hLp)
  obtain ⟨W,hcod,hform⟩ := trace_tail_subspace w v hw (diagonalTailTerm_summable N hX hσ) hv hτ
  refine ⟨W, ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ hτ).mp
    have h := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith only [h,hcod]
  · intro z hz
    change |analyticDiagonal N (fun j => line σ (t j)) z -
      finiteDiagonal N X (fun j => line σ (t j)) z| ≤ _
    rw [analytic_sub_finite_eq_tsum N hσ hX t z]
    change |∑' a, w a * ‖∑ j, z j*v a j‖^2| ≤ _
    rw [abs_of_nonneg (tsum_nonneg (fun a => mul_nonneg (hw a) (sq_nonneg _)))]
    exact hform z hz

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_preset_diagonal_loss

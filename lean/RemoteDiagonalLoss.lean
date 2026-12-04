import RemoteDiagonalCancellation
import RemoteDiagonalTailMass
import RemoteTraceTailSubspace

noncomputable section
open ConditionalGoldbach Filter Complex Finset
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Once the exponent is large enough, the part of the exact diagonal lost
by finite smoothing is small on a common subspace for all coefficients. -/
theorem eventually_diagonal_loss {c θ η : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hη : 0 < η) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D ≥ D₀, ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (t : Fin r → ℝ),
      let s (j : Fin r) := line (c/Real.log N) (t j)
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, |analyticDiagonal N s z - finiteDiagonal N (Real.exp (D*Real.log N)) s z| ≤
          η*(Real.log N)^2*‖z‖^2 := by
  let B := 8*(Real.log 4+4)/c^2
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  let D₀ := max 1 (2*B/(c*(η*θ)))
  refine ⟨D₀,le_max_left ..,?_⟩
  intro D hD
  have hD1 := (le_max_left _ _).trans hD
  have hDp : 0 < D := zero_lt_one.trans_le hD1
  have hscale : Real.exp (-D*c/2)*B ≤ η*θ := by
    have hb := (div_le_iff₀ (mul_pos hc (mul_pos hη hθ))).mp ((le_max_right ..).trans hD)
    have hexp := Real.add_one_le_exp (D*c/2)
    rw [show -D*c/2 = -(D*c/2) by ring,Real.exp_neg,inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith only [hb,mul_le_mul_of_nonneg_left hexp (mul_pos hη hθ).le,mul_pos hη hθ]
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (max c 1)] with N hL
  intro r t s
  let L := Real.log (N:ℝ)
  let σ := c/L
  let X := Real.exp (D*L)
  have hLc : c ≤ L := (le_max_left ..).trans hL
  have hL1 : 1 ≤ L := (le_max_right ..).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hσ : 0 < σ := div_pos hc hLp
  have hσ1 : σ ≤ 1 := (div_le_one hLp).mpr hLc
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos hDp hLp)
  let w := diagonalTailTerm N X σ
  let v (a : ℕ) (j : Fin r) : ℂ := ((a+1 : ℕ):ℂ)^(-I*(t j:ℂ))
  have hw := diagonalTailTerm_nonneg N hX σ
  have hv (a : ℕ) (j : Fin r) : ‖v a j‖ ≤ 1 := by
    dsimp only [v]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos a)]
    simp
  have hmass : ∑' a, w a ≤ (η*θ)*L^2 := by
    apply (diagonalTailMass_le N hD1 hL1 hc).trans
    have hnum : 1+σ/2 ≤ 2 := by linarith
    calc
      _ ≤ Real.exp (-D*c/2)*2*(Real.log 4+4)/(σ/2)^2 := by gcongr
      _ = (Real.exp (-D*c/2)*B)*L^2 := by dsimp [σ,B]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (sq_nonneg L)
  have hτ : 0 < η*L^2 := mul_pos hη (sq_pos_of_pos hLp)
  obtain ⟨W,hcod,hform⟩ := trace_tail_subspace w v hw (diagonalTailTerm_summable N hX hσ) hv hτ
  refine ⟨W,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ hτ).mp
    have h := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg r : (0:ℝ)≤r)
    linarith only [h,hcod]
  · intro z hz
    change |analyticDiagonal N (fun j => line σ (t j)) z-finiteDiagonal N X (fun j => line σ (t j)) z| ≤ _
    rw [analytic_sub_finite_eq_tsum N hσ hX t z]
    change |∑' a, w a * ‖∑ j, z j*v a j‖^2| ≤ _
    rw [abs_of_nonneg (tsum_nonneg (fun a => mul_nonneg (hw a) (sq_nonneg _)))]
    exact hform z hz

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_diagonal_loss

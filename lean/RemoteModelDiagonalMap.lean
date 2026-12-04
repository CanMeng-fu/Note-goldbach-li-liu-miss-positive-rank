import RemoteModelEulerGram
import RemoteSelbergGridEntries
import RemoteGammaGridLower
import ConditionalGoldbach.Proofs.ResidualAnalytic

noncomputable section
open ConditionalGoldbach Complex Filter Finset
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def gridMultiplier (N : ℕ) (c : ℝ) (j : ℕ) : ℂ :=
  let s := gridPoint c (Real.log N) j
  ((Real.pi:ℂ)/N)^s * gammaQuotient s

def gridDiagonalMap {r : ℕ} (N : ℕ) (c : ℝ) :
    EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r) where
  toFun z := WithLp.toLp 2 (fun j => gridMultiplier N c j * z j)
  map_add' x y := by apply PiLp.ext; intro j; exact mul_add _ _ _
  map_smul' a z := by apply PiLp.ext; intro j; exact mul_left_comm _ _ _

@[simp] theorem gridDiagonalMap_apply {r : ℕ} (N : ℕ) (c : ℝ)
    (z : EuclideanSpace ℂ (Fin r)) (j : Fin r) :
    gridDiagonalMap N c z j = gridMultiplier N c j * z j := rfl

theorem gridDiagonalMap_codim_le {r : ℕ} (N : ℕ) (c : ℝ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W.comap (gridDiagonalMap N c)) ≤
      Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W) := by
  let f := W.mkQ.comp (gridDiagonalMap N c)
  have he : LinearMap.ker f = W.comap (gridDiagonalMap N c) := by
    rw [show f = _ from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [← he, f.quotKerEquivRange.finrank_eq]
  exact (LinearMap.range f).finrank_le

theorem gridModel_diagonal_form {N r : ℕ} (hN : 0 < N) (c : ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    let s := fun i : Fin r => gridPoint c (Real.log N) i
    let x := gridDiagonalMap N c z
    (∑ i, ∑ j, z i*conj (z j)*(-continuedModel N (s i) (conj (s j)))).re =
      singularSeries N * (∑ i, ∑ j, x i*conj (x j)*
        (modelEulerGram N s i j * (-riemannZeta (1-(s i+conj (s j)))))).re := by
  dsimp only
  let s := fun i : Fin r => gridPoint c (Real.log N) i
  let x := gridDiagonalMap N c z
  let K := fun i j => modelEulerGram N s i j * (-riemannZeta (1-(s i+conj (s j))))
  have hn : (N:ℝ) > 0 := by exact_mod_cast hN
  have hbase : ((Real.pi:ℂ)/N) ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hN.ne')
  have hconj (j : Fin r) : conj (((Real.pi:ℂ)/N)^(s j)) = ((Real.pi:ℂ)/N)^(conj (s j)) := by
    simpa using conj_nonnegReal_cpow (Real.pi/N) (div_nonneg Real.pi_pos.le hn.le) (s j)
  have hentry (i j : Fin r) :
      z i*conj (z j)*(-continuedModel N (s i) (conj (s j))) =
        (singularSeries N:ℂ) * (x i*conj (x j)*K i j) := by
    change _ = _ * ((gridMultiplier N c i * z i)*conj (gridMultiplier N c j * z j)*K i j)
    simp only [continuedModel, K, modelEulerGram, gridMultiplier, Complex.cpow_add _ _ hbase,
      map_mul, gammaQuotient_conj, ← sub_sub]
    change _ = _ * (((((Real.pi:ℂ)/N)^(s i)*gammaQuotient (s i))*z i)*
      ((conj (((Real.pi:ℂ)/N)^(s j))*gammaQuotient (conj (s j)))*conj (z j))*
      (densityEulerProduct N (s i+conj (s j))*(-riemannZeta (1-s i-conj (s j)))))
    rw [hconj]
    ring
  change (∑ i, ∑ j, z i*conj (z j)*(-continuedModel N (s i) (conj (s j)))).re =
    singularSeries N * (∑ i, ∑ j, x i*conj (x j)*K i j).re
  simp_rw [hentry, ← Finset.mul_sum]
  simp [Complex.mul_re]

theorem eventually_gridMultiplier_lower {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ 2*(Real.log N)^2 → ∀ j : Fin r,
      Real.exp (-c)/4 ≤ ‖gridMultiplier N c j‖ := by
  have hGamma := eventually_gammaQuotient_norm_lower hc (K:=4*Real.pi*c) (by positivity)
  filter_upwards [hGamma, eventually_ge_atTop (2:ℕ)] with N hN htwo
  intro r hr j
  have hn : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hL := Real.log_pos hn
  have hg := hN _ (gridHeight_le hc hL hr j)
  change (1/4:ℝ) ≤ ‖gammaQuotient (gridPoint c (Real.log N) j)‖ at hg
  have hp : Real.exp (-c) ≤ ‖((Real.pi:ℂ)/N)^(gridPoint c (Real.log N) j)‖ := by
    rw [← Complex.ofReal_natCast N, ← Complex.ofReal_div, Complex.norm_cpow_eq_rpow_re_of_pos
      (div_pos Real.pi_pos (zero_lt_one.trans hn))]
    have hre' (x t : ℝ) : (line x t).re = x := by simp [line]
    have hRe : (gridPoint c (Real.log N) j).re = c/Real.log N := hre' _ _
    rw [hRe, Real.rpow_def_of_pos (div_pos Real.pi_pos (zero_lt_one.trans hn)), Real.exp_le_exp,
      Real.log_div Real.pi_ne_zero (zero_lt_one.trans hn).ne']
    have hnlog : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    calc
      -c = (-Real.log N)*(c/Real.log N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le hL.le)
  change _ ≤ ‖((Real.pi:ℂ)/N)^(gridPoint c (Real.log N) j)*gammaQuotient (gridPoint c (Real.log N) j)‖
  rw [norm_mul]
  simpa only [div_eq_mul_inv, one_mul] using mul_le_mul hp hg (by norm_num) (norm_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.gridDiagonalMap_codim_le
#print axioms LiLiuRemoteSelberg.gridModel_diagonal_form
#print axioms LiLiuRemoteSelberg.eventually_gridMultiplier_lower

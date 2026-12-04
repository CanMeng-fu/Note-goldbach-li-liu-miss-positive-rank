import RemoteModelEulerGram
import RemoteGammaGridLower
import ConditionalGoldbach.Proofs.ResidualAnalytic
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open ConditionalGoldbach Complex Filter Finset
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def lineMultiplier (N : ℕ) (s : ℂ) : ℂ :=
  ((Real.pi:ℂ)/N)^s * gammaQuotient s

def lineDiagonalMap {r : ℕ} (N : ℕ) (s : Fin r → ℂ) :
    EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r) where
  toFun z := WithLp.toLp 2 (fun j => lineMultiplier N (s j) * z j)
  map_add' x y := by apply PiLp.ext; intro j; exact mul_add _ _ _
  map_smul' a z := by apply PiLp.ext; intro j; exact mul_left_comm _ _ _

@[simp] theorem lineDiagonalMap_apply {r : ℕ} (N : ℕ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (j : Fin r) :
    lineDiagonalMap N s z j = lineMultiplier N (s j) * z j := rfl

theorem lineDiagonalMap_codim_le {r : ℕ} (N : ℕ) (s : Fin r → ℂ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W.comap (lineDiagonalMap N s)) ≤
      Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W) := by
  let f := W.mkQ.comp (lineDiagonalMap N s)
  have he : LinearMap.ker f = W.comap (lineDiagonalMap N s) := by
    rw [show f = _ from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [← he, f.quotKerEquivRange.finrank_eq]
  exact (LinearMap.range f).finrank_le

theorem lineModel_diagonal_form {N r : ℕ} (hN : 0 < N) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    let x := lineDiagonalMap N s z
    (∑ i, ∑ j, z i*conj (z j)*(-continuedModel N (s i) (conj (s j)))).re =
      singularSeries N * (∑ i, ∑ j, x i*conj (x j)*
        (modelEulerGram N s i j * (-riemannZeta (1-(s i+conj (s j)))))).re := by
  dsimp only
  let x := lineDiagonalMap N s z
  let K := fun i j => modelEulerGram N s i j * (-riemannZeta (1-(s i+conj (s j))))
  have hn : (N:ℝ) > 0 := by exact_mod_cast hN
  have hbase : ((Real.pi:ℂ)/N) ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hN.ne')
  have hconj (j : Fin r) : conj (((Real.pi:ℂ)/N)^(s j)) = ((Real.pi:ℂ)/N)^(conj (s j)) := by
    simpa using conj_nonnegReal_cpow (Real.pi/N) (div_nonneg Real.pi_pos.le hn.le) (s j)
  have hentry (i j : Fin r) :
      z i*conj (z j)*(-continuedModel N (s i) (conj (s j))) =
        (singularSeries N:ℂ) * (x i*conj (x j)*K i j) := by
    change _ = _ * ((lineMultiplier N (s i) * z i)*conj (lineMultiplier N (s j) * z j)*K i j)
    simp only [continuedModel, K, modelEulerGram, lineMultiplier, Complex.cpow_add _ _ hbase,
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

/-- The normalized model multiplier is bounded below uniformly in logarithmic height. -/
theorem eventually_lineMultiplier_lower {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ K*Real.log N →
      Real.exp (-c)/4 ≤ ‖lineMultiplier N (line (c/Real.log N) t)‖ := by
  filter_upwards [eventually_gammaQuotient_norm_lower hc hK, eventually_ge_atTop (2:ℕ)]
    with N hGamma htwo
  intro t ht
  have hn : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hL := Real.log_pos hn
  have hg := hGamma t ht
  have hp : Real.exp (-c) ≤ ‖((Real.pi:ℂ)/N)^(line (c/Real.log N) t)‖ := by
    rw [← Complex.ofReal_natCast N, ← Complex.ofReal_div, Complex.norm_cpow_eq_rpow_re_of_pos
      (div_pos Real.pi_pos (zero_lt_one.trans hn))]
    have hre (x y : ℝ) : (line x y).re = x := by simp [line]
    have hRe : (line (c/Real.log N) t).re = c/Real.log N := hre _ _
    rw [hRe, Real.rpow_def_of_pos (div_pos Real.pi_pos (zero_lt_one.trans hn)), Real.exp_le_exp,
      Real.log_div Real.pi_ne_zero (zero_lt_one.trans hn).ne']
    have hnlog : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    calc
      -c = (-Real.log N)*(c/Real.log N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le hL.le)
  rw [lineMultiplier,norm_mul]
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul hp hg (by norm_num) (norm_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.lineDiagonalMap_codim_le
#print axioms LiLiuRemoteSelberg.lineModel_diagonal_form
#print axioms LiLiuRemoteSelberg.eventually_lineMultiplier_lower

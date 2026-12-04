import RemoteRieszPolynomial
import RemoteRieszCharacterGram
import RemoteRieszCutoff

noncomputable section
open Complex ConditionalGoldbach LiLiuRemotePole LiLiuRemoteReflection

namespace LiLiuRemoteRiesz

/-- A single finite cutoff for all samples and all odd characters. The quadratic
form bound is for the unscaled Gram matrix and all complex coefficient vectors. -/
theorem growing_grid_gram_error {N r : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N) (hg : GRH N)
    {c K D : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hD : 4 ≤ D)
    (hL : 2 ≤ Real.log N) (hcL : 4*c ≤ Real.log N) (hr : (r:ℝ) ≤ 2*(Real.log N)^2)
    (t : Fin r → ℝ) (ht : ∀ i, |t i| ≤ K*Real.log N) (z : EuclideanSpace ℂ (Fin r)) :
    let L := Real.log N
    let X := Real.exp (2*D*L*Real.log L/c)
    let s := fun i => line (c/L) (t i)
    let C := cutoffConstant c K
    let B := 22400*(K+2)/c^2
    |‖∑ i, z i • oddSample (fun χ : Character N => logDerivative χ (s i))‖^2 -
      ‖∑ i, z i • oddSample (fun χ : Character N => primePolynomial χ (s i) X / rieszWeight (1/X))‖^2| ≤
      2*C*(2*B+C)*L^(9-D)*‖z‖^2 := by
  intro L X s C B
  let δ := c/(2*L)
  have hL2 : 2 ≤ L := hL
  have hLp : 0 < L := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ8 : δ ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*L)).mpr
    change 4*c ≤ L at hcL
    linarith
  have heq : 2*δ = c/L := by dsimp [δ]; field_simp
  have hX : 2 ≤ X := by
    have hfactor : 1 ≤ 2*D*L/c := by
      apply (le_div_iff₀ hc).mpr
      change 4*c ≤ L at hcL
      nlinarith [mul_nonneg (sub_nonneg.mpr hD) hLp.le]
    apply hL2.trans
    rw [← Real.exp_log hLp]
    change Real.exp (Real.log L) ≤ Real.exp (2*D*L*Real.log L/c)
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (2*D*L/c)*Real.log L := le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hfactor
      _ = _ := by ring
  have hC : 0 ≤ C := by dsimp [C, cutoffConstant]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have heps (i : Fin r) (χ : Character N) (hχ : χ ∈ oddCharacters N) :
      ‖logDerivative χ (s i) - primePolynomial χ (s i) X / rieszWeight (1/X)‖ ≤ C*L^(4-D) := by
    have h₁ := primePolynomial_approx hN hg χ (odd_character_ne_one _ (Finset.mem_filter.mp hχ).2)
      hδ hδ8 hX (t i)
    rw [heq] at h₁
    exact h₁.trans (by simpa only [X, δ, C, L, mul_assoc] using single_character_cutoff_bound hN hc hK hL (ht i) D)
  have hval (i : Fin r) (χ : Character N) (hχ : χ ∈ oddCharacters N) :
      ‖logDerivative χ (s i)‖ ≤ B*L^3 := by
    have h₁ := logDerivative_disk_explicit hδ (by linarith : δ ≤ 1) hN hg χ
      (odd_character_ne_one _ (Finset.mem_filter.mp hχ).2)
      (σ:=2*δ) ⟨by linarith, by linarith⟩ (t i)
    rw [heq] at h₁
    apply h₁.trans
    have h₂ := grid_height_log_le hN hK hL (ht i)
    rw [mul_assoc (34:ℝ)] at h₂
    have h₃ : Real.log (34*((N:ℝ)*(|t i|+2))) ≤ 50*(K+2)*L := by linarith
    calc
      _ ≤ (112/δ^2)*(50*(K+2)*L) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by dsimp [B, δ]; field_simp; ring
  have hb := odd_character_gram_perturbation he hN _ _ hval heps z
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hpow : L^(4-D) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hpow3 : 1 ≤ L^3 := one_le_pow₀ (by linarith)
  calc
    _ ≤ (2*L^2)*(C*L^(4-D))*(2*(B*L^3)+C*L^3) := by
      gcongr
      exact hpow.trans hpow3
    _ = 2*C*(2*B+C)*(L^(4-D)*L^5) := by ring
    _ = _ := by
      rw [show (9:ℝ)-D = (4-D)+(5:ℕ) by push_cast; ring, Real.rpow_add hLp, Real.rpow_natCast]

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.growing_grid_gram_error

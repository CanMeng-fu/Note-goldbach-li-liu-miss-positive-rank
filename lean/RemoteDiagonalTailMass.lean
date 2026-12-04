import ConditionalGoldbach.Proofs.CharacterReferencePolynomial

noncomputable section
open ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- The diagonal mass lost at the j-th coefficient under squared Perron smoothing. -/
def diagonalTailTerm (N : ℕ) (X σ : ℝ) (j : ℕ) : ℝ :=
  diagonalCoefficient N j * (j+1:ℕ)^(-2*σ) * (1-(smoothedPerronWeight X (j+1))^2)

theorem diagonalTailTerm_nonneg (N : ℕ) {X : ℝ} (hX : 1 < X) (σ : ℝ) (j : ℕ) :
    0 ≤ diagonalTailTerm N X σ j := by
  obtain ⟨h₀,h₁⟩ := smoothedPerronWeight_nonneg_le_one hX (j+1)
  have hs := pow_le_pow_left₀ h₀ h₁ 2
  exact mul_nonneg (mul_nonneg (diagonalCoefficient_nonneg N j) (Real.rpow_nonneg (by positivity) _))
    (sub_nonneg.mpr (by simpa only [one_pow] using hs))

theorem diagonalTailTerm_summable (N : ℕ) {X σ : ℝ} (hX : 1 < X) (hσ : 0 < σ) :
    Summable (diagonalTailTerm N X σ) := by
  apply (diagonalCoefficient_power_summable N σ hσ).of_nonneg_of_le
    (diagonalTailTerm_nonneg N hX σ)
  intro j
  apply mul_le_of_le_one_right
    (mul_nonneg (diagonalCoefficient_nonneg N j) (Real.rpow_nonneg (by positivity) _))
  linarith only [sq_nonneg (smoothedPerronWeight X (j+1))]

/-- On the support of the smoothing loss one extra half-power of the original
Dirichlet weight yields a uniform exponential saving. -/
theorem diagonalTailMass_le (N : ℕ) {D L c : ℝ} (hD : 1 ≤ D) (hL : 1 ≤ L) (hc : 0 < c) :
    let σ := c/L
    (∑' j, diagonalTailTerm N (Real.exp (D*L)) σ j) ≤
      Real.exp (-D*c/2)*(1+σ/2)*(Real.log 4+4)/(σ/2)^2 := by
  intro σ
  let X := Real.exp (D*L)
  let e := Real.exp (-D*c/2)
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hσ : 0 < σ := div_pos hc hLp
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos hDp hLp)
  have term (j : ℕ) : diagonalTailTerm N X σ j ≤
      e*(diagonalCoefficient N j * (j+1:ℕ)^(-2*(σ/2))) := by
    let n : ℝ := (j+1:ℕ)
    have hn : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hcoeff := diagonalCoefficient_nonneg N j
    by_cases hsmall : n ≤ Real.sqrt X
    · have hw : smoothedPerronWeight X (j+1) = 1 := ite_eq_left hsmall
      rw [diagonalTailTerm,hw,one_pow,sub_self,mul_zero]
      exact mul_nonneg he (mul_nonneg hcoeff (Real.rpow_nonneg hn.le _))
    · have hs := Real.log_le_log (Real.sqrt_pos.mpr (zero_lt_one.trans hX))
          (le_of_lt (lt_of_not_ge hsmall))
      rw [Real.log_sqrt (zero_lt_one.trans hX).le,show Real.log X = D*L from Real.log_exp _] at hs
      have hpow : n^(-σ) ≤ e := by
        rw [Real.rpow_def_of_pos hn]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hs hσ.le
        have hid : (D*L/2)*σ = D*c/2 := by dsimp [σ]; field_simp
        linarith only [h,hid]
      have hbase : 0 ≤ diagonalCoefficient N j*n^(-2*σ) :=
        mul_nonneg hcoeff (Real.rpow_nonneg hn.le _)
      change diagonalCoefficient N j*n^(-2*σ)*(1-(smoothedPerronWeight X (j+1))^2) ≤
        e*(diagonalCoefficient N j*n^(-2*(σ/2)))
      calc
        _ ≤ diagonalCoefficient N j*n^(-2*σ) := mul_le_of_le_one_right hbase
          (by linarith only [sq_nonneg (smoothedPerronWeight X (j+1))])
        _ = n^(-σ)*(diagonalCoefficient N j*n^(-2*(σ/2))) := by
          rw [show -2*σ = -σ + (-2*(σ/2)) by ring,Real.rpow_add hn]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (mul_nonneg hcoeff (Real.rpow_nonneg hn.le _))
  have hh := div_pos hσ (by norm_num : (0:ℝ)<2)
  calc
    _ ≤ ∑' j, e*(diagonalCoefficient N j*(j+1:ℕ)^(-2*(σ/2))) :=
      Summable.tsum_le_tsum term (diagonalTailTerm_summable N hX hσ)
        ((diagonalCoefficient_power_summable N (σ/2) hh).mul_left e)
    _ = e * ∑' j, diagonalCoefficient N j*(j+1:ℕ)^(-2*(σ/2)) := tsum_mul_left
    _ ≤ e * ((1+σ/2)*(Real.log 4+4)/(σ/2)^2) :=
      mul_le_mul_of_nonneg_left (diagonalCoefficient_series_bound N (σ/2) hh) he
    _ = _ := by dsimp only [e]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.diagonalTailTerm_nonneg
#print axioms LiLiuRemoteSelberg.diagonalTailTerm_summable
#print axioms LiLiuRemoteSelberg.diagonalTailMass_le

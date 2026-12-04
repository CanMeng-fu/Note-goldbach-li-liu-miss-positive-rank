import Conjectures.Goldbach.BlueSpectralCShortPerronCutoff

noncomputable section
open ConditionalGoldbach MeasureTheory Filter InnerProductSpace
namespace LiLiuUniformCutoff

theorem diagonal_operator_error {N m : ℕ} (big : Real.exp 10<(N:ℝ)) (hm : 1 ≤ m) :
    ‖BPC.Dd N m‖≤384*BPC.Jdecay*Real.exp (-(m:ℝ))*(Real.log N)^3 := by
  let L := Real.log N
  let a := alpha N
  let σ := 1+a/2
  let K := 128*BPC.Jdecay*L^2*Real.exp (-(m:ℝ))
  have h4 := (large_parameters big).1
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : 1≤L := BPC.log_ge_one h4
  have hL : 0<L := zero_lt_one.trans_le hL1
  have ha : 0<a := large_alpha_pos big
  have hσ : 1<σ := by dsimp [σ]; linarith
  have hJ := BPC.Jdecay_nonneg
  have hK : 0≤K := by dsimp [K]; positivity
  have hs : Summable (fun n : ℕ => (n:ℝ)^(-σ)) := Real.summable_nat_rpow.mpr (by linarith)
  have hs' := hs.mul_left K
  have hn' (n : ℕ) : ‖((BPC.tw N m n:ℝ):ℂ) • rankOne ℂ (BPC.cvec N n) (BPC.cvec N n)‖≤K*(n:ℝ)^(-σ) := by
    have htw := BPC.tw_nonneg (N:=N) (by omega) hm n
    rw [norm_smul,norm_rankOne,Complex.norm_real,Real.norm_of_nonneg htw,←sq]
    by_cases hn : (n:ℝ)≤(N:ℝ)^m
    · rw [BPC.tw_eq_zero_of_le hn,zero_mul]; positivity
    have hx : 0<(n:ℝ) := (pow_pos hN m).trans (lt_of_not_ge hn)
    have hnp : 0<n := Nat.cast_pos.mp hx
    have hl : (m:ℝ)*L≤Real.log n := by
      simpa [L,Real.log_pow] using (Real.log_le_log (pow_pos hN m) (lt_of_not_ge hn).le)
    have htail : (n:ℝ)^(-a)≤Real.exp (-(m:ℝ)) := by
      rw [Real.rpow_def_of_pos hx]
      apply Real.exp_le_exp.mpr
      change Real.log n*(-(1/L))≤_
      have := (le_div_iff₀ hL).mpr hl
      linarith only [show (m:ℝ)≤Real.log n/L from this,show Real.log n*(-(1/L))= -(Real.log n/L) by ring]
    have hlog : ArithmeticFunction.vonMangoldt n≤(4*L)*(n:ℝ)^(a/4) := by
      apply ArithmeticFunction.vonMangoldt_le_log.trans
      apply (Real.log_le_rpow_div hx.le (show 0<a/4 by positivity)).trans_eq
      change _/(1/L/4)=_
      field_simp
    have hlog2 := pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hlog 2
    have hcol := (BPC.cvec_spec N big n hnp).2
    have hpows : ((n:ℝ)^(a/4))^2*((n:ℝ)^(-(1/2+a)))^2=(n:ℝ)^(-a)*(n:ℝ)^(-σ) := by
      rw [sq,sq,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx]
      dsimp only [σ]; congr 1; ring
    calc
      _ ≤ ((4*L)*(n:ℝ)^(a/4))^2*(8*((n:ℝ)^(-(1/2+a)))^2*BPC.Jdecay) :=
        mul_le_mul ((BPC.tw_le (N:=N) (by omega) hm n).trans hlog2) hcol (by positivity) (by positivity)
      _ = (128*BPC.Jdecay*L^2)*(((n:ℝ)^(a/4))^2*((n:ℝ)^(-(1/2+a)))^2) := by ring
      _ ≤ K*(n:ℝ)^(-σ) := by
        rw [hpows]
        dsimp only [K]
        rw [←mul_assoc (128*BPC.Jdecay*L^2)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail (by positivity)) (Real.rpow_nonneg hx.le _)
  have hsum := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hn' hs'
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply (hsum.tsum_le_tsum hn' hs').trans
  rw [tsum_mul_left]
  have hseries := AnalyticNumberTheory.LargeSieve.tsum_nat_rpow_neg_le σ hσ
  have hden : 1/(σ-1)=2*L := by
    rw [show σ-1=(1/L)/2 by dsimp [σ,a,alpha,L]; ring]
    field_simp
  rw [hden] at hseries
  exact (mul_le_mul_of_nonneg_left (hseries.trans (by linarith : 1+2*L≤3*L)) hK).trans_eq (by dsimp [K,L]; ring)

end LiLiuUniformCutoff

#print axioms LiLiuUniformCutoff.diagonal_operator_error

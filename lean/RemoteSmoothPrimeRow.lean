import RemoteEqualShiftPhase
import RemotePerronLipschitz

noncomputable section
open Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def smoothPrimeRow {r : ℕ} (X σ : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) (n : ℕ) : ℂ :=
  ((Real.log n / Real.sqrt n * smoothedPerronWeight X n * Real.exp (-σ*Real.log n) : ℝ) : ℂ) *
    ∑ j, z j * Complex.exp (Complex.I * ((-t j * Real.log n : ℝ) : ℂ))

theorem longResidueCoeff_eq_smoothPrimeRow {r : ℕ} (X σ : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) {p : ℕ} (hp : p.Prime) :
    longResidueCoeff X (fun j => line σ (t j)) z p = smoothPrimeRow X σ t z p := by
  rw [longResidueCoeff_equal_shift X σ t z hp.pos]
  simp only [smoothPrimeRow,equalShiftAmplitude,lowAmplitude,mangoldt,
    ArithmeticFunction.vonMangoldt_apply_prime hp]

private theorem exponential_difference {a b R : ℝ} (ha : Real.exp a ≤ R) (hb : Real.exp b ≤ R) :
    |Real.exp a - Real.exp b| ≤ R*|a-b| := by
  have lower (x y : ℝ) : Real.exp y - Real.exp x ≤ Real.exp y*(y-x) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
    rw [←Real.exp_add,show y+(x-y)=x by ring] at h
    linarith only [h]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub,neg_sub]
    exact (lower a b).trans (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h))
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (lower b a).trans (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h))

private def phase (x : ℝ) : ℂ := Complex.exp (Complex.I*(x:ℂ))

private theorem phase_unit (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I]

private theorem phase_distance (x y : ℝ) : ‖phase x - phase y‖ ≤ |x-y| := by
  have hh : phase x - phase y = phase y * (phase (x-y)-1) := by
    unfold phase
    rw [mul_sub,mul_one,←Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [hh,norm_mul,phase_unit,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The row is Lipschitz in logarithmic distance, with the natural decay
in the reference index. Only the local variation of the Perron weight is used. -/
theorem smoothPrimeRow_log_lipschitz {r : ℕ} {X σ T B : ℝ} (hX : 1 < X)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hT : 0 ≤ T) (hB : 1 ≤ B)
    (t : Fin r → ℝ) (ht : ∀ j, |t j| ≤ T) (z : EuclideanSpace ℂ (Fin r))
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≤ 2*m)
    (hbn : Real.log n ≤ B) (_hbm : Real.log m ≤ B)
    (hw : |smoothedPerronWeight X m - smoothedPerronWeight X n| ≤ 2*|Real.log m-Real.log n|) :
    ‖smoothPrimeRow X σ t z m - smoothPrimeRow X σ t z n‖ ≤
      16*(1+T)*B*(r:ℝ)*‖z‖*|Real.log m-Real.log n| / Real.sqrt n := by
  let l (k : ℕ) := Real.log k
  let w := smoothedPerronWeight X
  let d (k : ℕ) := Real.exp (-(σ+1/2)*l k)
  let a (k : ℕ) := l k * w k
  let R := 2 / Real.sqrt n
  let g := |l m-l n|
  have hg : 0 ≤ g := abs_nonneg _
  have hBp : 0 ≤ B := zero_le_one.trans hB
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hwgt (k : ℕ) := smoothedPerronWeight_nonneg_le_one hX k
  have hl (k : ℕ) : 0 ≤ l k := Real.log_natCast_nonneg _
  have hdform (k : ℕ) (hk : 0 < k) : d k = Real.exp (-σ*l k) / Real.sqrt k := by
    change Real.exp (-(σ+1/2)*Real.log k) = _
    rw [show -(σ+1/2)*Real.log k = -σ*l k - Real.log k/2 by dsimp [l]; ring,Real.exp_sub,
      Real.exp_half,Real.exp_log (Nat.cast_pos.mpr hk)]
  have hdmax (k : ℕ) (hk : 0 < k) : d k ≤ 1 / Real.sqrt k := by
    rw [hdform k hk]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) (hl k)))
      (Real.sqrt_nonneg _)
  have hdn : d n ≤ R := (hdmax n hn).trans (div_le_div_of_nonneg_right (by norm_num) hsn.le)
  have hdm : d m ≤ R := by
    apply (hdmax m hm).trans
    apply (div_le_div_iff₀ hsm hsn).mpr
    have hcast : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hnm
    have hroot : Real.sqrt n ≤ 2 * Real.sqrt m := by
      apply (sq_le_sq₀ hsn.le (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),Real.sq_sqrt (Nat.cast_nonneg m)]
      linarith
    simpa using hroot
  have hdd : |d m - d n| ≤ R*((σ+1/2)*g) := by
    apply (exponential_difference hdm hdn).trans_eq
    rw [show -(σ+1/2)*l m - -(σ+1/2)*l n = -(σ+1/2)*(l m-l n) by ring,
      abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ σ+1/2)]
  have ha (k : ℕ) (hk : l k ≤ B) : |a k| ≤ B := by
    dsimp only [a]
    rw [abs_mul,abs_of_nonneg (hl k),abs_of_nonneg (hwgt k).1]
    exact (mul_le_of_le_one_right (hl k) (hwgt k).2).trans hk
  have hwa : |a m - a n| ≤ g + B*(2*g) := by
    rw [show a m - a n = (l m-l n)*w m + l n*(w m-w n) by dsimp [a]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hwgt m).1,abs_of_nonneg (hl n)]
    exact add_le_add (mul_le_of_le_one_right hg (hwgt m).2)
      (mul_le_mul hbn hw (abs_nonneg _) hBp)
  have had : |a m*d m - a n*d n| ≤ (g+B*(2*g))*R + B*(R*((σ+1/2)*g)) := by
    rw [show a m*d m - a n*d n = (a m-a n)*d m + a n*(d m-d n) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact add_le_add (mul_le_mul hwa hdm (Real.exp_pos _).le (by positivity))
      (mul_le_mul (ha n hbn) hdd (abs_nonneg _) hBp)
  have hadn : |a n*d n| ≤ B*R := by
    rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (ha n hbn) hdn (Real.exp_pos _).le hBp
  let v (j : Fin r) (k : ℕ) := phase (-t j*l k)
  let f (j : Fin r) (k : ℕ) := ((a k*d k : ℝ) : ℂ)*v j k
  have hfd (j : Fin r) : ‖f j m-f j n‖ ≤ 8*(1+T)*B*R*g := by
    have hv : ‖v j m-v j n‖ ≤ T*g := by
      apply (phase_distance ..).trans
      rw [show -t j*l m - -t j*l n = -t j*(l m-l n) by ring,abs_mul,abs_neg]
      exact mul_le_mul_of_nonneg_right (ht _) hg
    have hsplit : f j m-f j n =
        ((a m*d m-a n*d n : ℝ):ℂ)*v j m + ((a n*d n:ℝ):ℂ)*(v j m-v j n) := by
      dsimp [f]; push_cast; ring
    rw [hsplit]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      phase_unit, mul_one]
    apply (add_le_add had (mul_le_mul hadn hv (norm_nonneg _) (mul_nonneg hBp hR))).trans
    have h₁ := mul_le_mul_of_nonneg_right hB (mul_nonneg hR hg)
    have h₂ := mul_le_mul_of_nonneg_right hσ1 (mul_nonneg hBp (mul_nonneg hR hg))
    have h₃ := mul_nonneg hT (mul_nonneg hBp (mul_nonneg hR hg))
    nlinarith only [h₁,h₂,h₃,mul_nonneg hBp (mul_nonneg hR hg)]
  have hrow (k : ℕ) (hk : 0 < k) : smoothPrimeRow X σ t z k = ∑ j, z j*f j k := by
    unfold smoothPrimeRow
    rw [mul_sum]
    apply sum_congr rfl fun j _ => ?_
    dsimp only [f,v,phase,a]
    rw [hdform k hk]
    dsimp only [l,w]
    push_cast
    ring
  rw [hrow m hm,hrow n hn,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j : Fin r, ‖z‖*(8*(1+T)*B*R*g) := by
      apply sum_le_sum fun j _ => ?_
      rw [←mul_sub,norm_mul]
      exact mul_le_mul (PiLp.norm_apply_le z j) (hfd j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [R,g,l]; ring

/-- For the actual Perron weight the logarithmic slope bound is automatic. -/
theorem smoothPrimeRow_log_lipschitz_of_log {r : ℕ} {X σ T B : ℝ} (hlog : 1 ≤ Real.log X)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hT : 0 ≤ T) (hB : 1 ≤ B)
    (t : Fin r → ℝ) (ht : ∀ j, |t j| ≤ T) (z : EuclideanSpace ℂ (Fin r))
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≤ 2*m)
    (hbn : Real.log n ≤ B) (hbm : Real.log m ≤ B) :
    ‖smoothPrimeRow X σ t z m - smoothPrimeRow X σ t z n‖ ≤
      16*(1+T)*B*(r:ℝ)*‖z‖*|Real.log m-Real.log n| / Real.sqrt n := by
  by_cases hX : 1 < X
  · exact smoothPrimeRow_log_lipschitz hX hσ hσ1 hT hB t ht z hn hm hnm hbn hbm
      (perron_weight_log_lipschitz hX hlog hn hm)
  · have hlt : X < 1 := lt_of_le_of_ne (le_of_not_gt hX) (fun h => by norm_num [h] at hlog)
    have hsqrt : Real.sqrt X < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt)
    have hz (k : ℕ) (hk : 1 ≤ k) : smoothPrimeRow X σ t z k = 0 := by
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      simp [smoothPrimeRow,smoothedPerronWeight,not_le.mpr (hsqrt.trans_le hk'),
        not_le.mpr (hlt.trans_le hk')]
    rw [hz n hn,hz m hm,sub_zero,norm_zero]
    positivity

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.longResidueCoeff_eq_smoothPrimeRow
#print axioms LiLiuRemoteSelberg.smoothPrimeRow_log_lipschitz
#print axioms LiLiuRemoteSelberg.smoothPrimeRow_log_lipschitz_of_log

import RemoteHalfIntegerProduct

noncomputable section
open Finset Complex MeasureTheory AnalyticNumberTheory.DirichletSeries
open scoped Interval

namespace LiLiuRemoteSelberg

def factorDirichletSum (P : Finset (ℕ×ℕ)) (F : ℕ×ℕ→ℂ) (s : ℂ) :=
  ∑ a∈P,F a*((a.1:ℂ)^s)⁻¹*((a.2:ℂ)^s)⁻¹

def factorContour (P : Finset (ℕ×ℕ)) (F : ℕ×ℕ→ℂ) (x c H : ℝ) :=
  (1/(2*Real.pi:ℂ))*∫ t in (-H)..H,
    (x:ℂ)^(c+(t:ℂ)*I)/(c+(t:ℂ)*I)*factorDirichletSum P F (c+(t:ℂ)*I)

theorem factor_contour_kernel (P : Finset (ℕ×ℕ)) (F : ℕ×ℕ→ℂ) {x c : ℝ} (hx : 0<x) (hc : 0<c) (H : ℝ)
    (hp : ∀ a∈P,0<a.1 ∧ 0<a.2) :
    factorContour P F x c H=∑ a∈P,F a*perronKernel (x/(a.1*a.2:ℕ)) c H := by
  let s (t : ℝ) : ℂ := (c:ℂ)+(t:ℂ)*I
  let g (a : ℕ×ℕ) (t : ℝ) := F a*((x/(a.1*a.2:ℕ):ℝ):ℂ)^(s t)/(s t)
  have hs (t : ℝ) : s t≠0 := by
    intro h; have h' := congrArg Complex.re h; simp [s] at h'; linarith only [hc,h']
  have hcont : Continuous s := by dsimp [s]; fun_prop
  have hg (a : ℕ×ℕ) (ha : a∈P) : IntervalIntegrable (g a) volume (-H) H := by
    have hy : 0<x/(a.1*a.2:ℕ) := div_pos hx (Nat.cast_pos.mpr (Nat.mul_pos (hp a ha).1 (hp a ha).2))
    have hy' : ((x/(a.1*a.2:ℕ):ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
    exact ((continuous_const.mul ((continuous_const_cpow' hy').comp hcont)).div hcont hs).intervalIntegrable ..
  have row (t : ℝ) : (x:ℂ)^(s t)/(s t)*factorDirichletSum P F (s t)=∑ a∈P,g a t := by
    simp only [factorDirichletSum,mul_sum]
    apply sum_congr rfl fun a _ => ?_
    simp only [g,Complex.ofReal_div,Complex.ofReal_natCast,Nat.cast_mul]
    have hpow := Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg (a.1*a.2) : (0:ℝ)≤(a.1*a.2:ℕ)) (s t)
    simp only [Complex.ofReal_natCast,Nat.cast_mul,Complex.natCast_mul_natCast_cpow] at hpow
    rw [hpow]; push_cast; rw [Complex.natCast_mul_natCast_cpow]; ring
  change (1/(2*Real.pi:ℂ))*(∫ t in (-H)..H,(x:ℂ)^(s t)/(s t)*factorDirichletSum P F (s t))=_
  rw [intervalIntegral.integral_congr (fun t _ => row t)]
  rw [intervalIntegral.integral_finsetSum hg,mul_sum]
  apply sum_congr rfl fun a _ => ?_
  have he (t : ℝ) : g a t=F a*(((x/(a.1*a.2:ℕ):ℝ):ℂ)^(s t)/(s t)) := by dsimp [g]; ring
  simp only [he,intervalIntegral.integral_const_mul,perronKernel,s]; ring

/-- Removing the hyperbola uses only a common complex exponent on both
factors. The explicit truncation error decreases as the inverse height. -/
theorem factor_half_integer_transfer (P : Finset (ℕ×ℕ)) (F : ℕ×ℕ→ℂ) (m : ℕ) {K c H : ℝ}
    (hc : 0<c) (hH : 0<H) (hxK : (m:ℝ)+1/2≤K) (hp : ∀ a∈P,0<a.1 ∧ 0<a.2)
    (hK : ∀ a∈P,((a.1*a.2:ℕ):ℝ)≤K) :
    let x := (m:ℝ)+1/2
    ‖factorContour P F x c H-(∑ a∈P,(if a.1*a.2 ≤ m then F a else 0))‖≤
      (2*K*x^c/(Real.pi*H))*(∑ a∈P,‖F a‖) := by
  intro x
  rw [factor_contour_kernel P F (show 0<x by dsimp [x]; positivity) hc H hp,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  rw [mul_sum]
  apply sum_le_sum fun a ha => ?_
  have h := half_integer_product_kernel (Nat.mul_pos (hp a ha).1 (hp a ha).2) hc hH hxK (hK a ha)
  have he : (if a.1*a.2 ≤ m then F a else 0)=F a*(if a.1*a.2 ≤ m then 1 else 0) := by split_ifs <;> simp
  rw [he,←mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_comm ..)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.factor_contour_kernel
#print axioms LiLiuRemoteSelberg.factor_half_integer_transfer

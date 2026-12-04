import RemoteMellinShortSynthesis

noncomputable section
open Finset ConditionalGoldbach Complex MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace LiLiuRemoteSelberg

def trilinearContour (N R U V M : ℕ) [NeZero N] (S : Finset ℕ) (a : ℕ→ℂ) (x d H : ℝ) :=
  (1/(2*Real.pi:ℂ))*∫ t in (-H)..H, let s : ℂ := (d:ℂ)+(t:ℂ)*I
    (x:ℂ)^s/s*((2/(N.totient:ℂ))*∑ χ∈oddCharacters N,shortCharacterSum S a χ*
      (firstMellinFactor χ R U M s*secondMellinFactor χ V M s))

theorem trilinear_contour_eq {N : ℕ} [NeZero N] (R U V M : ℕ) (S : Finset ℕ) (a : ℕ→ℂ) {x d : ℝ}
    (hx : 0<x) (hd : 0<d) (H : ℝ) :
    (∑ p∈S,a p*characterContour N R U V M p x d H)=trilinearContour N R U V M S a x d H := by
  let s (t : ℝ) := (d:ℂ)+(t:ℂ)*I
  let k (t : ℝ) := (x:ℂ)^(s t)/s t
  let O (p : ℕ) (t : ℝ) := oddMellinCoefficient (N:=N) R U V M p (s t)
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hs0 (t : ℝ) : s t≠0 := by intro h; have hh := congrArg Complex.re h; simp [s] at hh; linarith only [hd,hh]
  have hk : Continuous k := (hs.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).div hs hs0
  have hpow (n : ℕ) (hn : 0<n) : Continuous (fun t => ((n:ℂ)^(s t))⁻¹) := by
    have hnc : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
    exact (hs.const_cpow (.inl hnc)).inv₀ (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hnc))
  have h₁ (χ : Character N) : Continuous (fun t => firstMellinFactor χ R U M (s t)) := by
    apply continuous_finsetSum _ (fun i hi => ?_)
    by_cases h : R < i ∧ i ≤ U
    · simp only [ite_eq_left h]; exact continuous_const.mul (hpow i (mem_Icc.mp hi).1)
    · simp only [ite_eq_right h]; exact continuous_const
  have h₂ (χ : Character N) : Continuous (fun t => secondMellinFactor χ V M (s t)) := by
    apply continuous_finsetSum _ (fun j hj => ?_)
    by_cases h : V < j
    · simp only [ite_eq_left h]; exact continuous_const.mul (hpow j (mem_Icc.mp hj).1)
    · simp only [ite_eq_right h]; exact continuous_const
  have hO (p : ℕ) : Continuous (O p) := continuous_const.mul (continuous_finsetSum _ (fun χ _ =>
    (continuous_const.mul (h₁ χ)).mul (h₂ χ)))
  have he := intervalIntegral.integral_finsetSum (μ:=volume) (a:= -H) (b:=H)
    (s:=S) (fun p _ => (continuous_const.mul (hk.mul (hO p)) : Continuous (fun t => a p*(k t*O p t))).intervalIntegrable ..)
  simp only [Pi.mul_apply] at he
  have hrow (t : ℝ) : (∑ p∈S,a p*(k t*O p t))=k t*((2/(N.totient:ℂ))*∑ χ∈oddCharacters N,
      shortCharacterSum S a χ*(firstMellinFactor χ R U M (s t)*secondMellinFactor χ V M (s t))) := by
    rw [←short_mellin_synthesis,mul_sum]; apply sum_congr rfl fun p _ => ?_; dsimp [O]; ring
  calc
    _ = (1/(2*Real.pi:ℂ))*(∑ p∈S,∫ t in (-H)..H,a p*(k t*O p t)) := by
      rw [mul_sum]; apply sum_congr rfl fun p _ => ?_; rw [intervalIntegral.integral_const_mul]; dsimp only [characterContour,k,O,s]; ring
    _ = _ := by rw [←he]; simp only [hrow]; rfl

/-- The full short-prime sum may be taken inside the contour. Its third
factor retains the actual amplitude difference at every product cutoff. -/
theorem weighted_trilinear_contour {N : ℕ} [NeZero N] (R U V M : ℕ) (S : Finset ℕ)
    (w : ℕ→ℕ→ℂ) {d : ℝ} (hd : 0<d) (H : ℝ) :
    let A (p : ℕ) := factorRowAmplitude N M p (w p)
    (∑ p∈S,weightedCharacterContour N R U V M p (w p) d H)=
      trilinearContour N R U V M S (fun p => A p M) ((M:ℝ)+1/2) d H+
        ∑ m∈range M,trilinearContour N R U V M S (fun p => A p m-A p (m+1)) ((m:ℝ)+1/2) d H := by
  intro A
  simp only [weightedCharacterContour,sum_add_distrib]
  rw [trilinear_contour_eq R U V M S _ (by positivity) hd H,sum_comm]
  congr 1; apply sum_congr rfl fun m _ => trilinear_contour_eq R U V M S _ (by positivity) hd H

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.trilinear_contour_eq
#print axioms LiLiuRemoteSelberg.weighted_trilinear_contour

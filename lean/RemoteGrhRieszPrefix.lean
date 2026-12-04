import RemoteFactorMellin
import RemoteRieszPolynomial
import RemoteUniformLogDerivative

noncomputable section
open Finset ConditionalGoldbach Complex LiLiuRemoteRiesz LiLiuRemotePole
namespace LiLiuRemoteSelberg

def rieszPrefixPairs (X : ℝ) := (Icc 1 ⌊X⌋₊) ×ˢ ({1} : Finset ℕ)
def rieszCriticalCoeff {N : ℕ} (χ : Character N) (X t : ℝ) (a : ℕ×ℕ) :=
  shiftedCoeff χ (line 0 t) a.1*rieszWeight ((a.1:ℝ)/X)

theorem riesz_weight_unit {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) : ‖rieszWeight u‖≤1 := by
  rw [rieszWeight,Set.indicator_of_mem hu,←Complex.ofReal_one,←Complex.ofReal_sub,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)]
  nlinarith only [hu.1,hu.2,mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]

theorem riesz_character_uniform {N : ℕ} [NeZero N] (hN : 4≤N) (hg : GRH N) (χ : Character N)
    (hχ : χ≠1) {δ X : ℝ} (hd : 0<δ) (hd' : δ≤1/8) (hX : 2≤X) (t : ℝ) :
    ‖primePolynomial χ (line (2*δ) t) X‖≤
      (112/δ^2+4*7168/Real.pi/δ^3)*(Real.log (34*((N:ℝ)*(|t|+2)))+1) := by
  let g := logDerivative χ (line (2*δ) t)
  let P := primePolynomial χ (line (2*δ) t) X
  let w := rieszWeight (1/X)
  let L := Real.log (34*((N:ℝ)*(|t|+2)))
  have hx : 0<X := by linarith
  have hu : 1/X∈Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hx).mpr (by linarith)⟩
  have hw : w≠0 := by
    have hlt := (div_lt_one hx).mpr (show 1<X by linarith)
    dsimp only [w,rieszWeight]; rw [Set.indicator_of_mem hu]; apply pow_ne_zero
    exact sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hlt)
  have hL : 0≤L := Real.log_nonneg (by
    have hn : (4:ℝ)≤N := by exact_mod_cast hN
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) (abs_nonneg t)])
  have h₁ := primePolynomial_approx hN hg χ hχ hd hd' hX t
  have h₂ := logDerivative_disk_explicit hd (by linarith) hN hg χ hχ (σ:=2*δ) ⟨by linarith,by linarith⟩ t
  have hpow : X^(-δ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hcoeff : (4*7168/Real.pi)*X^(-δ)/δ^3≤(4*7168/Real.pi)/δ^3 := by
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hpow) (by positivity)
  have h : ‖P/w‖≤(4*7168/Real.pi/δ^3)*(L+1)+(112/δ^2)*L := by
    have ht := norm_sub_le (P/w-g) (-g)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_sub_rev] at ht
    apply ht.trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_right hcoeff (by linarith : 0≤L+1))) h₂)
  calc
    ‖P‖ = ‖P/w‖*‖w‖ := by rw [←norm_mul,div_mul_cancel₀ _ hw]
    _ ≤ ‖P/w‖ := mul_le_of_le_one_right (norm_nonneg _) (riesz_weight_unit hu)
    _ ≤ _ := by
      apply h.trans
      change _≤(112/δ^2+4*7168/Real.pi/δ^3)*(L+1)
      have hpos : 0≤112/δ^2 := by positivity
      nlinarith only [hpos]

theorem riesz_prefix_polynomial {N : ℕ} (χ : Character N) (X t c v : ℝ) :
    factorDirichletSum (rieszPrefixPairs X) (rieszCriticalCoeff χ X t) (line c v)=
      -primePolynomial χ (line c (t+v)) X := by
  have hs (n : ℕ) (hn : 0<n) : shiftedCoeff χ (line 0 t) n * ((n:ℂ)^(line c v))⁻¹=shiftedCoeff χ (line c (t+v)) n := by
    have hnc : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
    have he : (1/2:ℂ)+line c (t+v)=(1/2+line 0 t)+line c v := by simp [line]; ring
    simp only [shiftedCoeff,he,Complex.cpow_add _ _ hnc]; ring
  have hsum (m : ℕ) (f : ℕ→ℂ) : (∑ n∈Icc 1 m,f n)=∑ n∈range m,f (n+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega),sum_range_succ,ih]
  simp only [factorDirichletSum,rieszPrefixPairs,Finset.sum_product,Finset.sum_singleton,rieszCriticalCoeff,
    Nat.cast_one,Complex.one_cpow,inv_one,mul_one,primePolynomial,neg_neg]
  have hh := hsum ⌊X⌋₊ (fun n => shiftedCoeff χ (line c (t+v)) n*rieszWeight ((n:ℝ)/X))
  simp only [Nat.cast_add,Nat.cast_one] at hh
  rw [←hh]
  apply sum_congr rfl fun n hn => ?_
  rw [←hs n (mem_Icc.mp hn).1]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.riesz_character_uniform
#print axioms LiLiuRemoteSelberg.riesz_prefix_polynomial

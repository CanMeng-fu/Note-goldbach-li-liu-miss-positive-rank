import UniformCutoffGram
import UniformCutoffDiagonal
import LiLiuComplexCompression

noncomputable section
open ConditionalGoldbach MeasureTheory
namespace LiLiuUniformCutoff

/-- Operator norm on the whole frozen Hardy space, at every positive integral cutoff. -/
theorem uniform_operator_error : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N], Even N →
    Real.exp 10<(N:ℝ) → 20≤Real.log N → GRH N → ∀ (ha : alpha N<beta) (m : ℕ), 1 ≤ m →
      ‖residualOperator ha N-BPC.Aop N m ha‖≤C*Real.exp (-(m:ℝ))*(Real.log N)^3 := by
  obtain ⟨C,hC,hp⟩ := prime_operator_error
  have hJ := BPC.Jdecay_nonneg
  refine ⟨C+384*BPC.Jdecay,by positivity,?_⟩
  intro N inst he big h20 hg ha m hm
  rw [show residualOperator ha N-BPC.Aop N m ha=BPC.Dp N m-BPC.Dd N m by unfold BPC.Aop; abel]
  exact ((norm_sub_le ..).trans (add_le_add (hp N he big h20 hg m hm)
    (diagonal_operator_error big hm))).trans_eq (by ring)

/-- A single cutoff of size 6 log log N transfers every strict spectral test
at once, with an additive threshold error independent of its dimension. -/
theorem short_cutoff_excess_suffices : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N], Even N →
    Real.exp 10<(N:ℝ) → 20≤Real.log N → GRH N → ∀ (ha : alpha N<beta) (m : ℕ), 1 ≤ m →
    6*Real.log (Real.log N)≤(m:ℝ) →
    ∀ (d : SpectralData (residualOperator ha N)) (k : ℕ) (τ : ℝ), 0<τ →
      ∀ J : (Fin k→ℂ) →ₗ[ℂ] HardySpace (alpha N) beta,
      (∀ x, x≠0 → (τ+C/(Real.log N)^3)*‖J x‖^2 < (inner ℂ (J x) (BPC.Aop N m ha (J x))).re) →
      ∃ i : Fin k→ℕ, Function.Injective i ∧ ∀ j,τ<d.values (i j) := by
  obtain ⟨C,hC,h⟩ := uniform_operator_error
  refine ⟨C,hC,?_⟩
  intro N inst he big h20 hg ha m hm h6 d k τ hτ J hJ
  let T := residualOperator ha N
  let A := BPC.Aop N m ha
  let L := Real.log N
  have hL : 0<L := by dsimp [L]; linarith
  have hdec : Real.exp (-(m:ℝ))≤(L^6)⁻¹ := by
    rw [← Real.exp_log (pow_pos hL 6),←Real.exp_neg,Real.log_pow]
    exact Real.exp_le_exp.mpr (by exact_mod_cast neg_le_neg h6)
  have hbudget : ‖T-A‖≤C/L^3 := by
    apply (h N he big h20 hg ha m hm).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec hC.le) (pow_nonneg hL.le 3)).trans_eq
    field_simp
  apply LiLiuPositiveRank.rank_of_complex_test d.basis d.values T d.diagonal d.squareSummable J hτ
  intro x hx
  let u := J x
  have hnorm := norm_inner_le_norm (𝕜:=ℂ) u ((T-A) u)
  have hr := (Complex.abs_re_le_norm (inner ℂ u ((T-A) u))).trans hnorm
  have hb := mul_le_mul_of_nonneg_left
    (((T-A).le_opNorm u).trans (mul_le_mul_of_nonneg_right hbudget (norm_nonneg _))) (norm_nonneg u)
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at hr
  have hbounded := (abs_le.mp (hr.trans hb)).1
  have hp : (τ+C/L^3)*‖u‖^2 < (inner ℂ u (A u)).re := hJ x hx
  change τ*‖u‖^2 < (inner ℂ u (T u)).re
  nlinarith only [hp,hbounded]

open Filter LiLiuPositiveRank in
/-- The cutoff approximation costs an arbitrarily small fraction of the
platform's original threshold on every sufficiently large admissible modulus. -/
theorem frozen_relative_cutoff {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10<(N:ℝ) → GRH N →
      ∀ ha : alpha N<beta,
      let L := Real.log N
      let k := max 1 ⌊L^2⌋₊
      let U := Real.exp 2/(2*Real.pi)*(1+256*(k:ℝ)^2*(∫ u : ℝ, deriv mirrorProfile u^2)/(∫ u : ℝ, mirrorProfile u^2))
      ‖residualOperator ha N-BPC.Aop N ⌈6*Real.log L⌉₊ ha‖ ≤ η*(LiLiuPositiveRank.singularSeries N/(4*Real.sqrt U)) := by
  obtain ⟨C,hC,h⟩ := uniform_operator_error
  obtain ⟨σ,hσ,hfloor⟩ := frozen_product_and_floor.2
  let A := Real.exp 2/(2*Real.pi)
  let B := 256*(∫ u : ℝ,deriv mirrorProfile u^2)/(∫ u : ℝ,mirrorProfile u^2)
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := div_pos (mul_pos (by norm_num) mirror_energy_pos) mirror_mass_pos
  let H := Real.sqrt (A*(1+B))
  have hH : 0<H := Real.sqrt_pos.mpr (by positivity)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 20,ht.eventually_ge_atTop (4*C*H/(η*σ))] with N h20 hprice
  intro inst he big hg ha L k U
  let m := ⌈6*Real.log L⌉₊
  have hL : 0<L := by change 20≤L at h20; linarith
  have h1 : 1≤L := by change 20≤L at h20; linarith
  have hlog : 1≤Real.log L := (Real.le_log_iff_exp_le hL).mpr (by change 20≤L at h20; linarith [Real.exp_one_lt_three])
  have hm : 6*Real.log L≤(m:ℝ) := Nat.le_ceil _
  have hm1 : 1 ≤ m := by exact_mod_cast (by linarith only [hlog,hm] : (1:ℝ) ≤ m)
  have hdec : Real.exp (-(m:ℝ))≤(L^6)⁻¹ := by
    rw [←Real.exp_log (pow_pos hL 6),←Real.exp_neg,Real.log_pow]
    exact Real.exp_le_exp.mpr (by exact_mod_cast neg_le_neg hm)
  have he₁ : ‖residualOperator ha N-BPC.Aop N m ha‖ ≤ C/L^3 := by
    apply (h N he big h20 hg ha m hm1).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec hC.le) (pow_nonneg hL.le 3)).trans_eq
    field_simp
  have hk : (k:ℝ)≤L^2 := by
    dsimp only [k]; rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_pow₀ h1) (Nat.floor_le (sq_nonneg _))
  have hL4 : 1≤(L^2)^2 := one_le_pow₀ (one_le_pow₀ h1)
  have heq : U=A*(1+B*(k:ℝ)^2) := by dsimp [U,A,B]; ring
  have hU : 0<U := by rw [heq]; positivity
  have hroot : Real.sqrt U ≤ H*L^2 := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [heq,mul_pow,show H^2=A*(1+B) from Real.sq_sqrt (by positivity)]
    have hR := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hB.le
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hL4 hR) hA.le]
  apply he₁.trans
  rw [←mul_div_assoc,div_le_div_iff₀ (pow_pos hL 3) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hU))]
  have hcL : 4*C*H≤L*(η*σ) := (div_le_iff₀ (mul_pos hη hσ)).mp hprice
  have hprice' := mul_le_mul_of_nonneg_right hcL (sq_nonneg L)
  have hσ' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfloor N) hη.le) (pow_nonneg hL.le 3)
  nlinarith only [mul_le_mul_of_nonneg_left hroot (by positivity : 0≤4*C),hprice',hσ']

end LiLiuUniformCutoff

#print axioms LiLiuUniformCutoff.uniform_operator_error
#print axioms LiLiuUniformCutoff.short_cutoff_excess_suffices
#print axioms LiLiuUniformCutoff.frozen_relative_cutoff

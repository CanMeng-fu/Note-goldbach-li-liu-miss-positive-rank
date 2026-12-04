import Conjectures.Goldbach.BlueSpectralPerronColumnEnergy
import Conjectures.Goldbach.BlueSpectralCShortPerronCutoff

noncomputable section
open ConditionalGoldbach MeasureTheory Filter Set Finset
namespace LiLiuUniformCutoff

/-- The error bound on both vertical edges controls a vector of the actual Hardy space. -/
theorem column_error : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10<(N:ℝ) →
    GRH N → ∀ χ∈oddCharacters N, ∀ m : ℕ, 1 ≤ m →
      ‖BPC.avec N χ + BPC.bvec N m χ‖^2 ≤ C*Real.exp (-2*(m:ℝ))*(Real.log N)^3/(m:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := BPE.core
  refine ⟨2*C,by positivity,?_⟩
  intro N inst he big hg χ hχ m hm
  have hodd := (Finset.mem_filter.mp hχ).2
  have hnon := odd_character_ne_one χ hodd
  obtain ⟨h4,_,ha⟩ := large_parameters big
  have ha0 := large_alpha_pos big
  have hb1 : beta≤1 := by norm_num [beta]
  let g (s : ℂ) := logDerivative χ s + BPE.column N m χ s
  have hd : Differentiable ℂ (BPE.column N m χ) := by
    unfold BPE.column
    apply Differentiable.fun_sum
    intro n hn
    exact ((BPC.cpowg_diff n (mem_Icc.mp hn).1).const_mul _).mul_const _
  obtain ⟨B,_,hB⟩ := BPC.logDeriv_quarter N h4 hg ha0 ha.le
  let M := ∑ n∈Icc 1 ⌊BPE.XX N m⌋₊,ArithmeticFunction.vonMangoldt n
  have hM : 0≤M := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hbound (s : ℂ) (hs : s.re∈Set.Icc (alpha N) beta) :
      ‖g s‖≤(B+M)*(1+|s.im|)^(1/4:ℝ) := by
    have hsamp := BPE.column_norm_le N m (by omega) hm χ s (ha0.le.trans hs.1)
    have hq : 1≤(1+|s.im|)^(1/4:ℝ) := Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
    exact (norm_add_le ..).trans ((add_le_add (hB χ hnon s hs) (hsamp.trans
      (le_mul_of_one_le_right hM hq))).trans_eq (add_mul ..).symm)
  have hs := BPC.colvec_spec ha0 ha g ((BPC.logDeriv_diffOn N hg χ hnon).add hd.differentiableOn) (B+M) hbound
  have heq : BPC.avec N χ + BPC.bvec N m χ=BPC.colvec (alpha N) beta g := by
    apply fourierLaplace_injective_strip ha
    intro s hmem
    rw [fourierLaplace_add _ _ hmem,BPC.avec_spec N big hg χ hnon s hmem,
      BPC.bvec_spec N big m χ s hmem,hs.1 s hmem,←add_div]
    rfl
  have herr (σ t : ℝ) : ‖g (line σ t)/(1+line σ t)‖^2 = BPE.errF N m χ σ t := by
    rw [BPE.errF_eq,norm_div,div_pow]
    simp only [g,BPE.Ecol,logDeriv_apply,logDerivative,add_comm]
  have h₁ := (h N he big hg χ hodd m hm (alpha N) le_rfl (ha.le.trans hb1)).2.2
  have h₂ := (h N he big hg χ hodd m hm beta ha.le hb1).2.2
  rw [heq,hs.2]
  simp_rw [herr]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Uniform in the odd character, with the same function represented in two Hardy spaces. -/
theorem exact_column_mass : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N], Real.exp 10<(N:ℝ) →
    20≤Real.log N → GRH N → ∀ χ : Character N, χ≠1 → ‖BPC.avec N χ‖^2≤C*(Real.log N)^3 := by
  obtain ⟨C,hC,hl⟩ := BPC.line_ms
  obtain ⟨F,hF,hf⟩ := BPC.far_line
  refine ⟨2*(C+F),by positivity,?_⟩
  intro N inst big h20 hg χ hχ
  obtain ⟨h4,_,ha⟩ := large_parameters big
  have h0 := large_alpha_pos big
  have hb : beta≤4 := by norm_num [beta]
  have ha' := ha.trans_le hb
  obtain ⟨B,_,hB⟩ := BPC.logDeriv_quarter N h4 hg h0 ha'.le
  let ψ := BPC.colvec (alpha N) 4 (logDerivative χ)
  let a := BPC.avec N χ
  have hs := BPC.colvec_spec h0 ha' _ (BPC.logDeriv_diffOn N hg χ hχ) B (hB χ hχ)
  have hfun : (ψ : ℝ→ℂ)=ᵐ[volume](a : ℝ→ℂ) := by
    apply BPC.cross_space le_rfl ha hb ψ a (Lp.memLp a)
    intro s hm
    exact (hs.1 s ⟨hm.1,hm.2.trans_le hb⟩).trans (BPC.avec_spec N big hg χ hχ s hm).symm
  have hint := (hardySpace_integrable_weighted_sq ψ).const_mul 2
  have hcomp : ‖a‖^2 ≤ 2*‖ψ‖^2 := by
    rw [hardySpace_norm_sq_integral,hardySpace_norm_sq_integral,←integral_const_mul]
    apply integral_mono_ae (hardySpace_integrable_weighted_sq a) hint
    filter_upwards [hfun] with τ hτ
    rw [←hτ]
    exact (mul_le_mul_of_nonneg_left (BPC.hardyWeight_le le_rfl ha.le hb τ) (sq_nonneg _)).trans_eq (by ring)
  have hL0 := BPC.log_ge_one h4
  have h20' : alpha N≤1/20 := by
    change 1/Real.log N≤1/20
    exact one_div_le_one_div_of_le (by norm_num) h20
  have h₁ := hl N h4 hg χ hχ (alpha N) h0 h20'
  rw [show C*(Real.log N)^2/alpha N=C*(Real.log N)^3 by simp only [alpha, div_eq_mul_inv, one_mul, inv_inv]; ring] at h₁
  have h₂ := hf N χ
  have hψ : ‖ψ‖^2≤C*(Real.log N)^3+F := by rw [show ‖ψ‖^2=_ from hs.2]; exact add_le_add h₁ h₂
  have h₃ := le_mul_of_one_le_right hF (one_le_pow₀ hL0 (n:=3))
  change ‖a‖^2≤_
  linarith only [hcomp,hψ,h₃]

end LiLiuUniformCutoff

#print axioms LiLiuUniformCutoff.column_error
#print axioms LiLiuUniformCutoff.exact_column_mass

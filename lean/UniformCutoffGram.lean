import UniformCutoffColumns

noncomputable section
open ConditionalGoldbach MeasureTheory Filter Set Finset InnerProductSpace
namespace LiLiuUniformCutoff

theorem signed_rankOne_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) : ‖rankOne ℂ a a-rankOne ℂ b b‖ ≤ ‖a+b‖*(2*‖a‖+‖a+b‖) := by
  have hid : rankOne ℂ a a-rankOne ℂ b b=rankOne ℂ (a+b) a-rankOne ℂ b (a+b) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply,rankOne_apply,inner_add_left,add_smul,smul_add]
    abel
  have hb := norm_sub_le (a+b) a
  rw [add_sub_cancel_left] at hb
  rw [hid]
  apply (norm_sub_le ..).trans
  rw [norm_rankOne,norm_rankOne]
  nlinarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg (a+b))]

theorem prime_operator_error : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10<(N:ℝ) →
    20≤Real.log N → GRH N → ∀ m : ℕ, 1 ≤ m →
      ‖BPC.Dp N m‖ ≤ C*Real.exp (-(m:ℝ))*(Real.log N)^3 := by
  obtain ⟨A,hA,ha⟩ := exact_column_mass
  obtain ⟨E,hE,he⟩ := column_error
  let C := Real.sqrt E*(2*Real.sqrt A+Real.sqrt E)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N inst even big h20 hg m hm
  let L := Real.log N
  let H := Real.sqrt (L^3)
  let d := Real.exp (-(m:ℝ))
  let α : ℝ := 2/N.totient
  have hα : 0≤α := by dsimp [α]; positivity
  have hL : 0≤L := Real.log_natCast_nonneg N
  have hH : 0≤H := Real.sqrt_nonneg _
  have hd : 0<d := Real.exp_pos _
  have hd1 : d≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hHs : H^2=L^3 := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-2*(m:ℝ))=d^2 := by dsimp [d]; rw [sq,←Real.exp_add]; congr 1; ring
  have hterm (χ : Character N) (hχ : χ∈oddCharacters N) :
      ‖rankOne ℂ (BPC.avec N χ) (BPC.avec N χ)-rankOne ℂ (BPC.bvec N m χ) (BPC.bvec N m χ)‖≤C*d*L^3 := by
    let a := BPC.avec N χ
    let b := BPC.bvec N m χ
    have h₁ : ‖a‖≤Real.sqrt A*H := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt hA.le,hHs]
      exact ha N big h20 hg χ (odd_character_ne_one χ (mem_filter.mp hχ).2)
    have h₂ : ‖a+b‖≤Real.sqrt E*d*H := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,mul_pow,Real.sq_sqrt hE.le,hHs,←hexp]
      exact (he N even big hg χ hχ m hm).trans (div_le_self (by positivity)
        (one_le_pow₀ (Nat.one_le_cast.mpr hm)))
    have h₄ : Real.sqrt E*d*H≤Real.sqrt E*H := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hd1) hH
    apply (signed_rankOne_loss a b).trans
    calc
      _ ≤ (Real.sqrt E*d*H)*(2*(Real.sqrt A*H)+Real.sqrt E*H) :=
        mul_le_mul h₂ (by linarith only [h₁,h₂,h₄]) (by positivity) (by positivity)
      _ = C*d*H^2 := by dsimp only [C]; ring
      _ = _ := by rw [hHs]
  unfold BPC.Dp
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _χ∈oddCharacters N,α*(C*d*L^3) := by
      apply sum_le_sum fun χ hχ => ?_
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (hterm χ hχ) hα
    _ = _ := by rw [←sum_mul,BPC.odd_count N even (large_parameters big).1,one_mul]

end LiLiuUniformCutoff

#print axioms LiLiuUniformCutoff.signed_rankOne_loss
#print axioms LiLiuUniformCutoff.prime_operator_error

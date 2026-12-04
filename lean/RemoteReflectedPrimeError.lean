import RemoteReflectedShiftScale
import RemoteReflectedSumError
import RemoteReflectedBudget
import RemoteSmoothPrimeRow
import RemotePerronLipschitz
import RemotePrimeRatioExpansion

noncomputable section
open Finset Filter ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

theorem short_row_norm {r p : ℕ} {X σ B : ℝ} (hX : 1<X) (hσ : 0≤σ)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (hb : Real.log p≤B) :
    ‖longResidueCoeff X (fun j => line σ (t j)) z p‖ ≤ (r:ℝ)*‖z‖*B/Real.sqrt p := by
  rw [synthesis_column]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j : Fin r, ‖z‖*lowAmplitude p := by
      apply sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (PiLp.norm_apply_le z j) (longColumnCoeff_norm_le hX
        (show 0 ≤ (line σ (t j)).re by simpa [line] using hσ) p) (norm_nonneg _) (norm_nonneg z)
    _ ≤ (r:ℝ)*‖z‖*(B/Real.sqrt p) := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (ArithmeticFunction.vonMangoldt_le_log.trans hb) (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

private theorem gradient_factor {P n : ℝ} (hp : 0<P) (hn : 0<n) (T B r Z : ℝ) :
    (r*Z*B/Real.sqrt P)*(16*(1+T)*B*r*Z*(2*P/n)/Real.sqrt n) =
      (32*(1+T)*B^2*r^2*Z^2)*(Real.sqrt P/n^(3/2:ℝ)) := by
  have hpow : n^(3/2:ℝ)=n*Real.sqrt n := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hn,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [hpow]
  field_simp
  nlinarith only [congrArg (fun v => 32*(1+T)*B^2*r^2*Z^2*v) (Real.sq_sqrt hp.le)]

/-- Freezing the smooth longer prime row at jN preserves the signed short leg
up to an arbitrarily small absolute error on every grid direction. -/
theorem eventually_reflected_prime_error {D H h c a : ℝ} (hD : 1≤D) (hH : 0≤H)
    (hh : 0<h) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r → ℝ, (∀ j, |t j|≤H*L) →
      ∀ (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ), (∀ p q, |w p q|≤1) →
        let f := longResidueCoeff X (fun j => line (c/L) (t j)) z
        let F := smoothPrimeRow X (c/L) t z
        ‖shortActualShifts N M A f w-shortImbalance N M A f F w‖ ≤ a*‖z‖^2 := by
  filter_upwards [eventually_reflected_shift_scale hD hh c,eventually_reflected_budget hD hH hh ha]
    with N hs hbgt
  intro L X M A r hr t ht z w hw f F
  obtain ⟨hn,hL1,hσ,_,hA,hlogs⟩ := hs
  change 2*A<N at hA
  let B := (D+3)*L
  let T := H*L
  let C := 32*(1+T)*B^2*(r:ℝ)^2*‖z‖^2
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hB : 1≤B := by dsimp only [B]; nlinarith only [mul_le_mul hD hL1 (by norm_num) (by linarith : 0≤D),hL1]
  have hT : 0≤T := mul_nonneg hH hL.le
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hlogX : 1 ≤ Real.log X := by rw [show X=Real.exp (D*L) by rfl,Real.log_exp]; nlinarith [hD,hL1]
  have hσ₀ : 0≤c/L := div_nonneg hc.le hL.le
  have hC : 0≤C := by dsimp only [C]; positivity
  apply (reflected_sum_error (show 0<N by omega) hC f F w ?_).trans
  · have h := mul_le_mul_of_nonneg_right (hbgt r hr) (sq_nonneg ‖z‖)
    dsimp only [C,B,T]
    linarith only [h]
  intro p hp j hj q hq
  have hpa := (mem_filter.mp hp).1
  have hp' : 0<p := (mem_Icc.mp hpa).1
  have hj' := (mem_Icc.mp hj).1
  have hbase : N ≤ j*N := by simpa only [one_mul] using Nat.mul_le_mul_right N hj'
  have hshort : 2*p < j*N := by have := (mem_Icc.mp hpa).2; omega
  obtain ⟨hq',hmn,hgap⟩ := reflected_partner_gap hshort hq
  obtain ⟨hpB,hnB,hplus,hminus⟩ := hlogs p hpa j hj
  have hqB : Real.log q ≤ B := by rcases hq with rfl|rfl <;> assumption
  have hn' : 0<j*N := by omega
  by_cases hsel : q ∈ (Icc 1 M).filter (largePrimeAt N)
  · have hfp := short_row_norm hX hσ₀ t z hpB
    have hdiff := smoothPrimeRow_log_lipschitz hX hσ₀ hσ hT hB t ht z hn' hq' hmn hnB hqB
      (perron_weight_log_lipschitz hX hlogX hn' hq')
    have hfg : f q = F q :=
      longResidueCoeff_eq_smoothPrimeRow X (c/L) t z ((mem_filter.mp hsel).2.1)
    rw [shiftEndpointWeight,ite_eq_left hsel,hfg,←map_sub,norm_mul,
      norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    have hweight := mul_le_of_le_one_right (norm_nonneg (f p)) (hw p q)
    have hf : ‖f p‖ ≤ (r:ℝ)*‖z‖*B/Real.sqrt p := hfp
    have hDq := hdiff.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap
      (show 0≤16*(1+T)*B*(r:ℝ)*‖z‖ by positivity)) (Real.sqrt_nonneg _))
    apply (mul_le_mul (hweight.trans hf) hDq (norm_nonneg _) (by positivity)).trans
    change _ ≤ C*(Real.sqrt p/((j*N:ℕ):ℝ)^(3/2:ℝ))
    exact (gradient_factor (Nat.cast_pos.mpr hp') (Nat.cast_pos.mpr hn') T B r ‖z‖).le
  · rw [shiftEndpointWeight,ite_eq_right hsel]
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]
    positivity

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_row_norm
#print axioms LiLiuRemoteSelberg.eventually_reflected_prime_error

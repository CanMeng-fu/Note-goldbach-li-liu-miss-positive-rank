import RemoteRaisedColumnRow
import RemoteFactorCapMass

noncomputable section
open Finset ArithmeticFunction ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def raisedFactorRow (N R U V p j : ℕ) := raisedColumnTail R U V (j*N+p)-raisedColumnTail R U V (j*N-p)

/-- The entire first-factor tail on the physical grid costs R times
the square root of the product ceiling divided by the first-factor cutoff. -/
theorem raised_factor_grid_bound {N M A U : ℕ} (hN : 4≤N) (hA : 2*A<N) (hU : 0<U)
    (R V r : ℕ) {X σ T B δ ρ h : ℝ}
    (hX : 1<X) (hx : 1≤Real.log X) (hσ : 0≤σ) (hσ1 : σ≤1) (hT : 0≤T) (hB : 1≤B) (hδ : 0<δ)
    (hlogY : (2+δ)*Real.log N≤B) (hlogp : ∀ p∈Icc 1 A,Real.log p≤B)
    (htop : ∀ j∈Icc 1 (M+1), Real.log (j*N:ℕ)≤B) (t : Fin r→ℝ) (ht : ∀ i, |t i|≤T)
    (z : EuclideanSpace ℂ (Fin r)) :
    let Y := Real.exp ((2+δ)*Real.log N)
    ‖midpointDiscrepancy N M A (longResidueCoeff X (fun i => line σ (t i)) z) (smoothPrimeRow X σ t z)
        (shiftWindowEnvelope N M δ ρ h) (raisedFactorRow N R U V)‖ ≤
      (76*(4/Real.log 2)*(1+T)*B^4*(r:ℝ)^2*(1+Real.log A))*((R:ℝ)*Real.sqrt Y/U)*‖z‖^2 := by
  intro Y
  let f := longResidueCoeff X (fun i => line σ (t i)) z
  let F := smoothPrimeRow X σ t z
  let W := shiftWindowEnvelope N M δ ρ h
  let K := 38*(R:ℝ)*(4/Real.log 2)*(1+T)*B^3*(r:ℝ)^2*‖z‖^2
  have hK : 0≤K := by dsimp [K]; positivity
  have hY : 0<Y := Real.exp_pos _
  have hBY : Real.log Y≤B := by simpa [Y] using hlogY
  have row (p : ℕ) (hp : p∈shortShiftPrimes N A) :
      ‖∑ j∈Icc 1 (M+1),f p*((W p (j*N+p)*raisedFactorRow N R U V p j:ℝ):ℂ)*conj (F (j*N))‖≤
        (K*(2*B*Real.sqrt Y/U))*(p:ℝ)⁻¹ := by
    obtain ⟨hpa,_,hcop⟩ := mem_filter.mp hp
    obtain ⟨hp0,hpA⟩ := mem_Icc.mp hpa
    have hs : 2*p<N := by omega
    let E := Ioc V (factorCap Y U p)
    let g (b j : ℕ) := f p*((W p (j*N+p)*raisedColumnDifference N R U p b j:ℝ):ℂ)*conj (F (j*N))
    have heq (j : ℕ) (hj : j∈Icc 1 (M+1)) :
        f p*((W p (j*N+p)*raisedFactorRow N R U V p j:ℝ):ℂ)*conj (F (j*N))=∑ b∈E,g b j := by
      by_cases hw : W p (j*N+p)=0
      · simp [g,hw]
      have hjN := le_mul_of_one_le_left (Nat.zero_le N) (mem_Icc.mp hj).1
      have hcap : (p:ℝ)*(j*N+p:ℕ)≤Y := envelope_product_cap (by omega : 1<N) hδ hp0 (by omega : 0<j*N+p) hw
      have hm : (p:ℝ)*(j*N-p:ℕ)≤Y := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show j*N-p≤j*N+p by omega)) (Nat.cast_nonneg p)).trans hcap
      have h₁ := raised_column_tail_cap hp0 hU (by omega : 0<j*N+p) hcap R V
      have h₂ := raised_column_tail_cap hp0 hU (by omega : 0<j*N-p) hm R V
      simp only [raisedFactorRow,h₁,h₂,←sum_sub_distrib,E,g,raisedColumnDifference,
        mul_sum,Complex.ofReal_sum,sum_mul]
    rw [sum_congr rfl heq,sum_comm]
    apply (norm_sum_le ..).trans
    have hb (b : ℕ) (hb : b∈E) : ‖∑ j∈Icc 1 (M+1),g b j‖≤K*(vonMangoldt b/(Real.sqrt p*Real.sqrt U*Real.sqrt b)) := by
      have hb0 : 0<b := (Nat.zero_le V).trans_lt (mem_Ioc.mp hb).1
      exact raised_column_row_bound hN hcop hs hb0 hU R r hX hx hσ hσ1 hT hB hδ (hbp:=hlogp p hpa)
        (hub:=factor_cap_log hp0 hU hb0 (mem_Ioc.mp hb).2 hY.le hBY) htop t ht z
    apply (sum_le_sum hb).trans
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (factor_cap_column_sum hp0 hU hY.le (zero_le_one.trans hB) hBY V) hK).trans_eq (mul_assoc ..).symm
  have hh : (∑ p∈shortShiftPrimes N A,(p:ℝ)⁻¹)≤1+Real.log A := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log A
  apply (norm_sum_le ..).trans ((sum_le_sum row).trans ?_)
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left hh (show 0≤K*(2*B*Real.sqrt Y/U) by positivity)).trans_eq
  dsimp only [K]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.raised_factor_grid_bound

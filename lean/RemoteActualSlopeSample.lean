import RemoteRemainingSlopeSample

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- A common-height energy bound for the actual short part, with the original
prime cutoffs and signs. Only a signed correlation of distinct nearby slopes
with large determinant appears on the right. -/
theorem eventually_actual_slope_sample {D H δ ρ h c γ a : ℝ}
    (hD : 1≤D) (hH : 0≤H) (hδ : 0<δ) (hρ : 0<ρ) (hh : 0<h) (hc : 0<c)
    (hγ : 0<γ) (hγ' : γ≤Real.log 2) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      let T := ⌊(N:ℝ)/L^16⌋₊
      let W := shiftWindowEnvelope N M δ ρ h
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r → ℝ, (∀ i, abs (t i)≤H*L) →
        ∀ (s : ℕ) (Z : Fin s → EuclideanSpace ℂ (Fin r)),
          ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
            let sv (i : Fin r) := line (c/L) (t i+v);
            (∑ i, (weightedPrimeOff N D sv (Z i) (largeShiftWindowWeight N δ ρ h) -
              weightedPrimeOff N D sv (Z i) (longWindowWeight N A δ ρ h))^2) ≤
              8*(∑ i, (remainingSlopeCorrelation S (fun e => imbalanceHeightCoeff N X (c/L) t (Z i) W e.1 e.2)
                N T γ d n m).re) + a*(∑ i, ‖Z i‖^4) := by
  let η := min 1 (a/10)
  have hη : 0<η := lt_min zero_lt_one (by positivity)
  have hη1 : η≤1 := min_le_left ..
  have hηa : η≤a/10 := min_le_right ..
  obtain ⟨K,hK,hs⟩ := eventually_remaining_slope_sample hD hh hγ hγ' hη
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,eventually_prime_imbalance_transfer hD (add_nonneg hH hK.le) hδ hρ hh hc hη,
    eventually_ge_atTop (2:ℕ)] with N hs htr hn2
  intro L X M A S T W
  obtain ⟨d,n,m,hd,hn,hmd,hs⟩ := hs
  refine ⟨d,n,m,hd,hn,hmd,?_⟩
  intro r hr t ht s Z
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  obtain ⟨v,hv,hv',hf⟩ := hs r hr (c/L) (div_pos hc hL).le t W
    (shift_window_envelope_abs_le hδ N M ρ h) s Z
  let tv (i : Fin r) := t i+v
  let sv (i : Fin r) := line (c/L) (tv i)
  let F (i : Fin s) := translatedPrimeImbalance N M A X (c/L) t (Z i) W v
  let Q (i : Fin s) := weightedPrimeOff N D sv (Z i) (largeShiftWindowWeight N δ ρ h) -
    weightedPrimeOff N D sv (Z i) (longWindowWeight N A δ ρ h)
  let C (i : Fin s) := remainingSlopeCorrelation S (fun e => imbalanceHeightCoeff N X (c/L) t (Z i) W e.1 e.2)
    N T γ d n m
  have ht' (i : Fin r) : abs (tv i)≤(H+K)*L := by
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg hv]
    linarith only [ht i,hv']
  have he (i : Fin s) : (Q i)^2 ≤ 8*‖F i‖^2+2*η^2*‖Z i‖^4 := by
    have hdiff := htr r hr tv ht' (Z i)
    change abs (weightedPrimeOff N D sv (Z i) (largeShiftWindowWeight N δ ρ h) -
      (weightedPrimeOff N D sv (Z i) (longWindowWeight N A δ ρ h) + 2*(F i).re))≤η*‖Z i‖^2 at hdiff
    have hb : abs (Q i-2*(F i).re) ≤ η*‖Z i‖^2 := by simpa only [Q,sub_add_eq_sub_sub] using hdiff
    have hq : abs (Q i) ≤ η*‖Z i‖^2+2*‖F i‖ := calc
      _ = abs ((Q i-2*(F i).re)+2*(F i).re) := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hb (by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at hsq
    nlinarith only [hsq,sq_nonneg (η*‖Z i‖^2-2*‖F i‖)]
  refine ⟨v,hv,hv',?_⟩
  have hsum := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hsum
  change ∑ i, ‖F i‖^2 ≤ (∑ i, (C i).re)+η*(∑ i, ‖Z i‖^4) at hf
  change ∑ i, (Q i)^2 ≤ 8*(∑ i, (C i).re)+a*(∑ i, ‖Z i‖^4)
  have hcoef : 8*η+2*η^2≤a := by linarith only [mul_le_mul_of_nonneg_left hη1 hη.le,hηa]
  have hbudget := mul_le_mul_of_nonneg_right hcoef (sum_nonneg (s:=univ) (fun i _ => pow_nonneg (norm_nonneg (Z i)) 4))
  linarith only [hsum,hf,hbudget]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_actual_slope_sample
